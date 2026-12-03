"""Pinned, bounded research-helper compile; never an official root verdict.

prepare/receipt run on an isolated Actions runner. compile runs with no
network, read-only inputs/toolchain, and only its explicit output writable.
This script neither modifies nor invokes the official OMA proof checker.
"""
from datetime import datetime, timezone
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time

PINS = {
    'canonical_commit': 'd61454e96eda304c0866bf78fa53f2c8ba011321',
    'formal_commit': '9097e2f90e66d2f6244209cb1c07f7120d17ec53',
    'mathlib_commit': '0df444a360eaa60ab8c11dca51a86af692955474',
    'manifest_sha256': 'c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9',
    'lean_toolchain': 'leanprover/lean4:v4.33.1',
    'lean_commit': '819816b2e0a3bf405af45ae5c7af2491d8f5bee6',
    'statement_blob': '8e6f47db25dce111b34a67c5e5c0c7e474202d37',
    'statement_sha256': '25bfbaabd622fca54b35b71a17311b81a8c59ce21db9e8dc1223b03ecd8c99f5',
    'installer_sha256': 'a620ff1641616222c8d37c54845492004bb84d6877cdbc944dd65c1aa685bf53',
}
MODULES = ['Geometry35', 'Sinz35', 'Encoding35', 'Rup35', 'CertificateBridge35']
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
STATEMENT = 'statements/oeis-a214294.lean'
STATEMENT_MODULE = 'OMAStatements.S_oeis_a214294'
MODULE_SECONDS = 480
AUDIT_SECONDS = 180


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2)+'\n')


def git(root, *args):
    env = dict(os.environ, GIT_OPTIONAL_LOCKS='0', GIT_NO_LAZY_FETCH='1')
    return subprocess.check_output(['git', '-C', str(root), *args],
                                   text=True, env=env).strip()


def request(packet):
    data = json.loads((packet/'ci/helper-request.json').read_text())
    if data['pins'] != PINS or [m['name'] for m in data['modules']] != MODULES:
        raise ValueError('Request pins or topological module order changed')
    if data.get('research_helpers_only') is not True or data.get('full_root_accepted') is not False:
        raise ValueError('This request is restricted to conditional research helpers')
    for module in data['modules']:
        if module['source'] != 'derived/'+module['name']+'.lean':
            raise ValueError('Source path outside the fixed helper set')
        if sha(packet/module['source']) != module['sha256']:
            raise ValueError('Helper source hash mismatch: '+module['name'])
        if not module['declarations'] or any(
            re.fullmatch(r'Packing35\.[A-Za-z0-9_.]+', name) is None
            for name in module['declarations']
        ):
            raise ValueError('Invalid or missing theorem names')
    return data


def prepare(args):
    packet, formal, canonical, results = map(Path, [args.packet,args.formal,args.canonical,args.results])
    packet, formal, canonical, results = [p.resolve() for p in [packet,formal,canonical,results]]
    results.mkdir(parents=True, exist_ok=True)
    data = request(packet)
    assert git(canonical, 'rev-parse', 'HEAD') == PINS['canonical_commit']
    assert git(canonical, 'rev-parse', 'HEAD:'+STATEMENT) == PINS['statement_blob']
    assert git(canonical, 'hash-object', STATEMENT) == PINS['statement_blob']
    assert sha(canonical/STATEMENT) == PINS['statement_sha256']
    assert git(formal, 'rev-parse', 'HEAD') == PINS['formal_commit']
    assert sha(formal/'lake-manifest.json') == PINS['manifest_sha256']
    assert (formal/'lean-toolchain').read_text().strip() == PINS['lean_toolchain']
    manifest = json.loads((formal/'lake-manifest.json').read_text())
    assert next(p['rev'] for p in manifest['packages'] if p['name']=='mathlib') == PINS['mathlib_commit']
    installer = Path(args.installer).resolve()
    assert sha(installer) == PINS['installer_sha256']
    destination = formal/'OMAStatements/S_oeis_a214294.lean'
    destination.parent.mkdir(exist_ok=True)
    shutil.copyfile(canonical/STATEMENT, destination)
    lakefile = formal/'lakefile.toml'
    contents = lakefile.read_text()
    if 'name = "OMAStatements"' in contents:
        raise ValueError('Unexpected preexisting staged statement library')
    lakefile.write_text(contents+'\n[[lean_lib]]\nname = "OMAStatements"\nglobs = ["OMAStatements.+"]\nleanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
    (results/'source').mkdir(exist_ok=True)
    for module in data['modules']:
        shutil.copyfile(packet/module['source'], results/'source'/(module['name']+'.lean'))
    shutil.copyfile(canonical/STATEMENT, results/'pinned-statement.lean')
    shutil.copyfile(packet/'ci/helper-request.json', results/'helper-request.json')
    shutil.copyfile(Path(__file__), results/'a214294-helper-check.py')
    write_json(results/'source-validation.json', {
        'verified_at_utc': datetime.now(timezone.utc).isoformat(),
        'pins': PINS, 'source_pins_passed': True,
        'evidence_commit': os.environ.get('GITHUB_SHA'),
        'request_sha256': sha(packet/'ci/helper-request.json'),
        'script_sha256': sha(Path(__file__)),
        'research_helpers_only': True, 'full_root_accepted': False,
    })


def parse_messages(path):
    messages, bad_lines = [], []
    if path.exists():
        for index, line in enumerate(path.read_text().splitlines(), 1):
            if not line.strip():
                continue
            try:
                message = json.loads(line)
                if not isinstance(message, dict):
                    raise ValueError('Message must be an object')
                messages.append(message)
            except (json.JSONDecodeError, ValueError):
                bad_lines.append(index)
    return messages, bad_lines


def compile_module(lean, name, source, cwd, output, env, seconds):
    log = output/(name+'.jsonl')
    error_log = output/(name+'.stderr.log')
    object_path = output/'build'/(name+'.olean')
    command = [lean, '-j1', '--json', '-DautoImplicit=false',
               '-DmaxHeartbeats=1000000', '-DmaxRecDepth=4096',
               '-o', str(object_path), str(source)]
    started = time.monotonic()
    timed_out = False
    with log.open('w') as stdout, error_log.open('w') as stderr:
        try:
            process = subprocess.run(command, cwd=cwd, env=env, stdout=stdout,
                                     stderr=stderr, timeout=seconds)
            code = process.returncode
        except subprocess.TimeoutExpired:
            timed_out = True
            code = 124
    messages, bad_lines = parse_messages(log)
    errors = [m for m in messages if m.get('severity') == 'error']
    success = (code == 0 and not errors and not bad_lines and object_path.exists()
               and object_path.stat().st_size > 0)
    row = {'module':name, 'command':command, 'timeout_seconds':seconds,
           'elapsed_seconds':time.monotonic()-started, 'exit_code':code,
           'timed_out':timed_out, 'kernel_compile_success':success,
           'source_sha256':sha(Path(cwd)/source), 'compiler_errors':errors,
           'json_parse_error_lines':bad_lines}
    if success:
        row['olean_sha256'] = sha(object_path)
    return row


def compile_helpers(args):
    packet, formal, output = [Path(p).resolve() for p in [args.packet,args.formal,args.output]]
    data = request(packet)
    assert git(formal, 'rev-parse', 'HEAD') == PINS['formal_commit']
    assert sha(formal/'lake-manifest.json') == PINS['manifest_sha256']
    assert sha(formal/'OMAStatements/S_oeis_a214294.lean') == PINS['statement_sha256']
    assert (formal/'.lake/build/lib/lean/OMAStatements/S_oeis_a214294.olean').is_file()
    version = subprocess.check_output([args.lean,'--version'], text=True).strip()
    if 'version 4.33.1,' not in version or ('commit '+PINS['lean_commit']+',') not in version:
        raise ValueError('Compiler release mismatch')
    manifest = json.loads((formal/'lake-manifest.json').read_text())
    dependency_heads = {p['name']:git(formal/'.lake/packages'/p['name'],'rev-parse','HEAD')
                        for p in manifest['packages']}
    if dependency_heads != {p['name']:p['rev'] for p in manifest['packages']}:
        raise ValueError('Installed package Git HEADs differ from the pinned manifest')
    (output/'build').mkdir(parents=True, exist_ok=True)
    paths = [output/'build', formal/'.lake/build/lib/lean']
    paths += [formal/'.lake/packages'/p['name']/'.lake/build/lib/lean' for p in manifest['packages']]
    env = dict(os.environ, LEAN_PATH=':'.join(map(str,paths)), LEAN_ABORT_ON_PANIC='1')
    ledger = {'research_helpers_only':True, 'full_root_accepted':False,
              'lean_version':version, 'dependency_heads':dependency_heads,
              'runtime_pins_verified':True,
              'statement_olean_sha256':sha(formal/'.lake/build/lib/lean/OMAStatements/S_oeis_a214294.olean'),
              'modules':[], 'all_modules_compiled':False}
    write_json(output/'compile-ledger.json', ledger)
    for module in data['modules']:
        row = compile_module(args.lean, module['name'], Path(module['name']+'.lean'),
                             packet/'derived', output, env, MODULE_SECONDS)
        ledger['modules'].append(row)
        write_json(output/'compile-ledger.json',ledger)
        print(json.dumps(row),flush=True)
        if not row['kernel_compile_success']:
            raise SystemExit(row['exit_code'] or 1)
    ledger['all_modules_compiled'] = True
    audit = output/'A214294HelperAudit.lean'
    names = [name for module in data['modules'] for name in module['declarations']]
    audit.write_text('import CertificateBridge35\n\n'+''.join(
        '#check '+name+'\n#print axioms '+name+'\n' for name in names))
    ledger['audit'] = compile_module(args.lean,'A214294HelperAudit',Path(audit.name),
                                     output,output,env,AUDIT_SECONDS)
    write_json(output/'compile-ledger.json',ledger)
    if not ledger['audit']['kernel_compile_success']:
        raise SystemExit(ledger['audit']['exit_code'] or 1)


def summarize(results, exit_code):
    data = json.loads((results/'helper-request.json').read_text())
    names = [name for module in data['modules'] for name in module['declarations']]
    ledger_path = results/'compile-ledger.json'
    ledger = json.loads(ledger_path.read_text()) if ledger_path.exists() else {}
    messages, bad_lines = parse_messages(results/'A214294HelperAudit.jsonl')
    reports = {}
    for name in names:
        pattern = re.compile(r"^'"+re.escape(name)+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$")
        for message in messages:
            match = pattern.fullmatch(str(message.get('data','')).strip())
            if match:
                reports[name] = [] if match.group(1) is None else [x.strip() for x in match.group(1).split(',') if x.strip()]
    rows = ledger.get('modules',[])
    compiled = (exit_code == 0 and [row.get('module') for row in rows] == MODULES
                and all(row.get('kernel_compile_success') is True for row in rows)
                and ledger.get('all_modules_compiled') is True
                and ledger.get('audit',{}).get('kernel_compile_success') is True
                and not bad_lines and not any(m.get('severity') == 'error' for m in messages))
    allowed = set(reports) == set(names) and all(set(values) <= ALLOWED for values in reports.values())
    validation_path = results/'source-validation.json'
    validation = json.loads(validation_path.read_text()) if validation_path.exists() else {}
    pinned = (validation.get('source_pins_passed') is True and validation.get('pins') == PINS
              and ledger.get('runtime_pins_verified') is True
              and ledger.get('dependency_heads',{}).get('mathlib') == PINS['mathlib_commit'])
    receipt = {
        'kind':'research_helpers_only', 'research_helpers_only':True,
        'target':'oeis-a214294', 'full_root_accepted':False,
        'official_tools_check_sh_run':False, 'root_certificate_available':False,
        'kernel_compile_success':bool(compiled), 'axioms_allowed':allowed,
        'pinned_inputs_verified':pinned, 'helper_check_passed':bool(compiled and allowed and pinned),
        'exit_code':exit_code, 'pins':PINS, 'axioms':reports,
        'missing_axiom_reports':sorted(set(names)-set(reports)),
        'audit_json_parse_error_lines':bad_lines, 'compile_ledger':ledger,
        'evidence_commit':validation.get('evidence_commit'),
        'request_sha256':sha(results/'helper-request.json'),
        'source_sha256':{module['name']:module['sha256'] for module in data['modules']},
        'limitation':'All root-disproof bridges retain explicit unproved finite-bound or checked-trace premises. No size-35 UNSAT certificate is provided; no official submission acceptance or merge is claimed.',
    }
    return receipt


def receipt(args):
    results = Path(args.results).resolve()
    report = summarize(results,args.exit_code)
    write_json(results/'research-helper-receipt.json', report)
    print(json.dumps(report,indent=2))
    if not report['helper_check_passed']:
        raise SystemExit(1)


def main():
    parser = argparse.ArgumentParser()
    sub = parser.add_subparsers(dest='mode',required=True)
    pre = sub.add_parser('prepare')
    for name in ['packet','formal','canonical','results','installer']:
        pre.add_argument('--'+name,required=True)
    comp = sub.add_parser('compile')
    for name in ['packet','formal','output','lean']:
        comp.add_argument('--'+name,required=True)
    rec = sub.add_parser('receipt')
    rec.add_argument('--results',required=True)
    rec.add_argument('--exit-code',required=True,type=int)
    args = parser.parse_args()
    {'prepare':prepare,'compile':compile_helpers,'receipt':receipt}[args.mode](args)


if __name__ == '__main__':
    main()
