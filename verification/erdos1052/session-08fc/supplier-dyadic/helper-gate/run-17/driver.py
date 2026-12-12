#!/usr/bin/env python3
"""Rebuild and fresh-kernel replay the exact 17-helper supplier gate.

No prior local objects are reused. This checks helper theorems only; it does not
claim the registered Erdos1052 root or the official repository checker passed.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
import traceback

SESSION = 'sess-20261211-2258-08fc'
VERSION = 'Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)'
RELEASE = '890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235'
BINARY_HASHES = {
    'lean': 'e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550',
    'leanchecker': '84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0',
}
FLAGS = ['-j1', '-DwarningAsError=true', '-DElab.async=false',
         '-DautoImplicit=false', '-DrelaxedAutoImplicit=false',
         '-DmaxHeartbeats=4000000', '-DmaxRecDepth=4096', '--json']
PREFIX = 'verification/erdos1052/session-08fc/supplier-dyadic/'
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
AUDIT_MODULE = 'SupplierDyadic08fc.HelperGateAudit'
IDENT = r'[A-Za-z_][A-Za-z0-9_\x27]*(?:\.[A-Za-z_][A-Za-z0-9_\x27]*)*'
ORIGINAL = [
    ('SplitForestDyadic', '54de97dc50f865409a481b60c54a21da8ed46bf8078b5a25727ee72ab907a2de'),
    ('SplitForestProducts', 'eb79bc4381767b3411cc438049e3922dab0a136e6e6f0b4291bc88b2492cc877'),
    ('SplitForestValuations', 'bcebb260b51d8f5f65d3198f0b03094e23cf425cd8bdc7d2cb46e36b29488476'),
    ('SplitForestCancellation', '4ac9c76d0bd574bb46b2f5c477fc65045670b85dbaa2e91eab69cfc1ba8bc424'),
    ('SplitForestAnchors', '92329b35f25a984c7c99bbcf508e3eb293445a73cf723c9c5dba739293d8d7a1'),
    ('SplitForestBound', 'bf49f81de3bd66f99d47d2e9ad4634ec1d2b72984f06f291d42d5dbb89dde703'),
    ('SplitForestReachability', 'ffc37966ea6eab3fa2bc80f82b64ab65fb6020e6be2b3863ab51e01decedddf0'),
]
NORMAL = ['total_binary', 'normalized_cross', 'strict_euler_cap', 'vertex_gt_one',
          'vertex_gt_level', 'threshold_cross', 'threshold_cross_strict']
EULER = ['euler_gap_cons', 'linear_le_gap', 'weighted_prod_le_linear',
         'weighted_prod_le_gap', 'gap_le_weighted_euler']
SCALE = ['scaled_mass_lt', 'scaled_mass_near', 'scaled_mass_near_strict']
TAIL = ['subtree_vertex_le_power', 'subtree_suffix_power_bound']
OWN = [('Normalization', NORMAL), ('EulerProducts', EULER), ('Scale', SCALE), ('TailSuffix', TAIL)]
CONTRACTS = [
    ('NormalizationContract', 'NormalizationContract.lean', 'SupplierDyadic08fcContract', NORMAL),
    ('EulerProductsContract', 'euler-products-contract.lean', 'SupplierDyadic08fc.EulerProductsContract',
     ['gap_step', 'linear_bound', 'weighted_linear', 'weighted_excess', 'telescoping']),
    ('ScaleContract', 'ScaleContract.lean', 'SupplierDyadic08fcContract', SCALE),
    ('TailSuffixContract', 'tail-suffix-contract.lean', 'SupplierDyadic08fc.TailSuffixContract',
     ['vertex_power', 'suffix_power']),
]


def require(value, message):
    if not value:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()


def utc():
    return datetime.now(timezone.utc).isoformat()


def clean_code(text):
    """Remove nested comments and strings while preserving source line numbers."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if depth:
            if text.startswith('/-', i):
                depth, i = depth + 1, i + 2
            elif text.startswith('-/', i):
                depth, i = depth - 1, i + 2
            else:
                if text[i] == '\n':
                    out.append('\n')
                i += 1
        elif text.startswith('--', i):
            end = text.find('\n', i)
            i = len(text) if end < 0 else end
            out.append(' ')
        elif text.startswith('/-', i):
            depth, i = 1, i + 2
            out.append(' ')
        elif text[i] == '"':
            i, closed = i + 1, False
            while i < len(text):
                if text[i] == '\\':
                    i += 2
                elif text[i] == '"':
                    i, closed = i + 1, True
                    break
                else:
                    if text[i] == '\n':
                        out.append('\n')
                    i += 1
            require(closed, 'Unterminated string')
            out.append(' ')
        else:
            out.append(text[i])
            i += 1
    require(depth == 0, 'Unterminated comment')
    return ''.join(out)


def census(raw):
    code = clean_code(raw.decode('utf-8'))
    require(not re.search(r'\b(?:sorry|admit|axiom|unsafe|partial|native_decide|run_tac|'
                          r'implemented_by|initialize|elab|macro|syntax|extern|skipKernelTC|'
                          r'trustCompiler)\b|#\s*(?:eval|exec)', code), 'Forbidden proof bypass')
    for option in re.finditer(r'\bset_option\s+(warningAsError|Elab\.async|autoImplicit|relaxedAutoImplicit)\s+(\S+)', code):
        expected = 'true' if option[1] == 'warningAsError' else 'false'
        require(option[2] == expected, 'Source weakens a strict compiler option')
    stack, public, private, imports, reports = [], [], [], [], []
    for number, line in enumerate(code.splitlines(), 1):
        text = line.strip()
        opening = re.fullmatch(r'namespace\s+(' + IDENT + ')', text)
        section = re.fullmatch(r'(?:noncomputable\s+)?section(?:\s+(' + IDENT + '))?', text)
        ending = re.fullmatch(r'end(?:\s+(' + IDENT + '))?', text)
        if opening:
            stack.append(('namespace', opening[1]))
        elif section:
            stack.append(('section', section[1] or ''))
        elif ending:
            require(stack, 'Unmatched scope end')
            _, label = stack.pop()
            require(not ending[1] or ending[1] == label, 'Mismatched scope end')
        else:
            match = re.match(r'(?:@\[[^\]]*\]\s*)*(?:(public|protected|private)\s+)?'
                             r'(?:theorem|lemma)\s+(' + IDENT + r')\b', text)
            if match:
                prefix = '.'.join(label for kind, label in stack if kind == 'namespace')
                name = (prefix + '.' if prefix else '') + match[2]
                (private if match[1] == 'private' else public).append(name)
        if re.match(r'import\b', text):
            names = text.split()[1:]
            require(names and all(re.fullmatch(IDENT, name) for name in names), 'Unsupported import')
            imports.extend(names)
        if text.startswith('#'):
            match = re.fullmatch(r'#print axioms (' + IDENT + ')', text)
            require(match is not None, 'Unexpected command in committed input')
            reports.append({'line': number, 'name': match[1]})
    require(not stack, 'Unclosed scope')
    require(len(public) + len(private) == len(re.findall(r'\b(?:theorem|lemma)\b', code)),
            'Unsupported theorem syntax')
    require(len(set(public + private)) == len(public + private), 'Duplicate theorem')
    require(len(imports) == len(re.findall(r'\bimport\b', code)), 'Unsupported import declaration')
    return {'imports': imports, 'public_theorems': public, 'private_theorems': private,
            'embedded_axiom_reports': reports}


def entries():
    result = []
    for name, expected in ORIGINAL:
        result.append({'module': name, 'path': 'lemmas/' + name + '.lean',
                       'kind': 'original', 'pinned_sha256': expected})
    for name in ['Subtree', 'ForestRanks']:
        result.append({'module': 'lemmas.DyadicRankF2f3.' + name,
                       'path': 'lemmas/DyadicRankF2f3/' + name + '.lean', 'kind': 'peer'})
    for name, names in OWN:
        result.append({'module': 'SupplierDyadic08fc.' + name,
                       'path': 'lemmas/SupplierDyadic08fc/' + name + '.lean', 'kind': 'own',
                       'expected_public': ['SupplierDyadic08fc.' + n for n in names]})
    for module, path, namespace, names in CONTRACTS:
        result.append({'module': 'SupplierDyadic08fc.' + module, 'path': PREFIX + path,
                       'kind': 'contract', 'expected_public': [namespace + '.' + n for n in names]})
    return result


def audit_source(manifest):
    lines = ['prelude'] + ['import ' + item['module'] for item in manifest['entries'] if item['kind'] == 'contract']
    lines += ['', '/-! Exact named type and axiom audits for the frozen 17 supplier helpers. -/', '']
    expected = []
    for name in manifest['audit_names']:
        lines.append('#check @_root_.' + name)
        type_line = len(lines)
        lines.append('#print axioms _root_.' + name)
        expected.append({'name': name, 'type_line': type_line, 'axiom_line': len(lines)})
    return ('\n'.join(lines) + '\n').encode(), expected


def make_manifest(repository, checkpoint):
    require(re.fullmatch(r'[0-9a-f]{40}', checkpoint), 'Checkpoint must be a full immutable Git SHA')
    selected, previous = [], {'Init', 'Std'}
    for fixed in entries():
        raw = subprocess.check_output(['git', 'show', checkpoint + ':' + fixed['path']], cwd=repository)
        require((repository / fixed['path']).read_bytes() == raw, 'Working bytes differ: ' + fixed['path'])
        require('pinned_sha256' not in fixed or sha(raw) == fixed['pinned_sha256'], 'Original source changed')
        item = {**fixed, 'bytes': len(raw), 'sha256': sha(raw), 'git_blob': blob(raw), **census(raw)}
        require('expected_public' not in fixed or item['public_theorems'] == fixed['expected_public'],
                'Frozen public theorem surface differs: ' + fixed['path'])
        require(item['imports'] and set(item['imports']) <= previous, 'Unapproved or unbuilt import')
        selected.append(item)
        previous.add(item['module'])
    audits = [name for item in selected if item['kind'] in ('own', 'contract') for name in item['public_theorems']]
    require(len(audits) == 34 and len(set(audits)) == 34, 'The gate must contain exactly 34 distinct named audits')
    graph = {item['module']: item['imports'] for item in selected}
    reached, pending = set(), [item['module'] for item in selected if item['kind'] == 'contract']
    while pending:
        module = pending.pop()
        if module in reached or module not in graph:
            continue
        reached.add(module)
        pending.extend(graph[module])
    require(reached == set(graph), 'Selected source is outside the final fresh replay closure')
    manifest = {'schema': 1, 'session': SESSION, 'source_checkpoint': checkpoint,
                'source_count': 13, 'contract_module_count': 4, 'own_theorem_count': 17,
                'contract_theorem_count': 17, 'flags': FLAGS, 'entries': selected,
                'audit_names': audits, 'reachable_modules': sorted(reached),
                'fresh_module': AUDIT_MODULE, 'registered_root_solved': False}
    raw, expected = audit_source(manifest)
    manifest['audit_source_sha256'] = sha(raw)
    manifest['audit_positions'] = expected
    return manifest


def parse_axioms(name, report):
    if report == "'" + name + "' does not depend on any axioms":
        return []
    match = re.fullmatch(re.escape("'" + name + "'") + r' depends on axioms:\s*\[([^\]]*)\]', report)
    require(match is not None, 'Unrecognized named axiom report: ' + name)
    axioms = sorted(part.strip() for part in match[1].split(',') if part.strip())
    require(set(axioms) <= ALLOWED_AXIOMS, 'Nonstandard axiom in ' + name)
    return axioms


def execute(args, manifest_raw):
    manifest = json.loads(manifest_raw)
    require(not args.output.exists(), 'Output directory already exists; evidence is never overwritten')
    args.output.mkdir(parents=True)
    project = args.output / 'project'
    project.mkdir()
    (args.output / 'logs').mkdir()
    (args.output / 'runtime').mkdir()
    (args.output / 'manifest.json').write_bytes(manifest_raw)
    (args.output / 'driver.py').write_bytes(Path(__file__).read_bytes())
    lean = args.runtime / 'bin/lean'
    checker = args.runtime / 'bin/leanchecker'
    environment = {key: value for key, value in os.environ.items() if not key.startswith('LEAN_')
                   and key not in ('LD_PRELOAD', 'LD_LIBRARY_PATH')}
    environment['PATH'] = str(lean.parent) + os.pathsep + environment.get('PATH', '')
    environment['LEAN_PATH'] = str(project)
    environment['LEAN_NUM_THREADS'] = '1'
    receipt = {'schema': 1, 'session': SESSION, 'state': 'running', 'started_utc': utc(),
               'source_checkpoint': manifest['source_checkpoint'], 'manifest_sha256': sha(manifest_raw),
               'driver_sha256': sha(Path(__file__).read_bytes()), 'flags': FLAGS,
               'scope': '17 supplier helper theorems and their complete imported Init/Std closure',
               'registered_root_solved': False, 'official_stock_checker_verdict': None,
               'commands': [], 'sources': [], 'named_audits': {}, 'runtime': {},
               'environment_overrides': {'LEAN_PATH': str(project), 'LEAN_NUM_THREADS': '1',
                                         'PATH_prefix': str(lean.parent)},
               'invocation': [sys.executable, str(Path(__file__).resolve()), *sys.argv[1:]]}

    def save():
        (args.output / 'receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')

    def run(label, command, cwd, timeout=600):
        start = time.monotonic()
        try:
            p = subprocess.run([str(x) for x in command], cwd=cwd, env=environment,
                               capture_output=True, timeout=timeout)
            code, stdout, stderr = p.returncode, p.stdout, p.stderr
        except subprocess.TimeoutExpired as error:
            code, stdout, stderr = 124, error.stdout or b'', error.stderr or b''
        streams = {}
        for name, data in [('stdout', stdout), ('stderr', stderr)]:
            relative = 'logs/' + label + '.' + name
            (args.output / relative).write_bytes(data)
            streams[name] = {'path': relative, 'bytes': len(data), 'sha256': sha(data)}
        receipt['commands'].append({'label': label, 'command': [str(x) for x in command],
            'cwd': str(cwd), 'exit_code': code, 'seconds': round(time.monotonic() - start, 6), **streams})
        save()
        print(label, 'exit', code, flush=True)
        require(code == 0, label + ': nonzero exit; see raw streams')
        require(not stderr, label + ': nonempty stderr; see raw stream')
        return stdout

    def runtime_census():
        result = {}
        for top in ['Init', 'Std']:
            paths = list((args.runtime / 'lib/lean' / top).rglob('*.olean*'))
            paths += list((args.runtime / 'lib/lean').glob(top + '.olean*'))
            for path in sorted(paths):
                require(path.is_file() and not path.is_symlink(), 'Non-regular runtime object')
                result[path.relative_to(args.runtime).as_posix()] = {'bytes': path.stat().st_size(), 'sha256': sha(path.read_bytes())}
        return result

    try:
        regenerated = make_manifest(args.repository, manifest['source_checkpoint'])
        require(regenerated == manifest, 'Manifest differs from its immutable exact Git source graph')
        receipt['observed_head'] = run('starting-git-head', ['git', 'rev-parse', 'HEAD'], args.repository).decode().strip()
        receipt['source_commit_object'] = run('git-source-commit', ['git', 'cat-file', '-p', manifest['source_checkpoint']], args.repository).decode()
        runtime_receipts = {}
        for filename in ['INSTALL_RECEIPT.json', 'INSTALL_CHECKER_RECEIPT.json', 'INSTALL_STD_RECEIPT.json']:
            raw = (args.runtime.parent / filename).read_bytes()
            data = json.loads(raw)
            require(data['archive_sha256'] == RELEASE and data['archive_bytes'] == 570405234,
                    'Runtime installation source differs')
            (args.output / 'runtime' / filename).write_bytes(raw)
            runtime_receipts[filename] = {'bytes': len(raw), 'sha256': sha(raw)}
        binaries = {}
        for name, expected in BINARY_HASHES.items():
            actual = sha((args.runtime / 'bin' / name).read_bytes())
            require(actual == expected, 'Official binary differs: ' + name)
            binaries[name] = actual
        version = run('lean-version', [lean, '--version'], project).decode().strip()
        require(version == VERSION, 'Unexpected exact Lean version')
        runtime_objects = runtime_census()
        std = json.loads((args.output / 'runtime/INSTALL_STD_RECEIPT.json').read_bytes())
        for path, expected in std['sha256'].items():
            relative = str(Path(path).relative_to(args.runtime.name))
            require(runtime_objects[relative]['sha256'] == expected, 'Installed official Std object changed')
        require(sum(1 for name in runtime_objects if name.startswith('lib/lean/Std/') or name.startswith('lib/lean/Std.')) == std['selected_files'],
                'Unexpected extra or missing Std runtime object')
        runtime_raw = (json.dumps(runtime_objects, indent=2) + '\n').encode()
        (args.output / 'runtime/objects.json').write_bytes(runtime_raw)
        receipt['runtime'] = {'version': version, 'release_sha256': RELEASE,
            'binaries': binaries, 'install_receipts': runtime_receipts,
            'object_manifest_sha256': sha(runtime_raw), 'object_count': len(runtime_objects),
            'std_objects_checked_against_install_receipt': std['selected_files']}
        for index, item in enumerate(manifest['entries'], 1):
            raw = run(f'git-source-{index}', ['git', 'show', manifest['source_checkpoint'] + ':' + item['path']], args.repository)
            require(sha(raw) == item['sha256'] and blob(raw) == item['git_blob'], 'Exact source binding differs')
            source = Path(*item['module'].split('.')).with_suffix('.lean')
            path = project / source
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(raw)
            original = args.output / 'sources' / item['path']
            original.parent.mkdir(parents=True, exist_ok=True)
            original.write_bytes(raw)
            output = source.with_suffix('.olean')
            stdout = run(f'compile-{index}', [lean, *FLAGS, '--root=.', '-o', output, source], project)
            messages = [json.loads(line) for line in stdout.splitlines() if line.strip()]
            reports = item['embedded_axiom_reports']
            require(len(messages) == len(reports), 'Unexpected compiler diagnostic count: ' + item['module'])
            embedded = []
            for message, report in zip(messages, reports):
                require(message['severity'] == 'information' and message['pos']['line'] == report['line']
                        and message['pos']['column'] == 0 and Path(message['fileName']).name == source.name,
                        'Unexpected contract audit position')
                embedded.append({'name': report['name'], 'axioms': parse_axioms(report['name'], message['data'].strip())})
            objects = {p.relative_to(project).as_posix(): {'bytes': p.stat().st_size(), 'sha256': sha(p.read_bytes())}
                       for p in sorted(path.parent.glob(path.stem + '.olean*')) if p.is_file()}
            require(str(output) in objects, 'Missing compiled main object')
            receipt['sources'].append({**item, 'staged_source': str(source), 'objects': objects,
                                       'embedded_axioms': embedded, 'state': 'strictly_compiled'})
            save()
        audit, positions = audit_source(manifest)
        require(sha(audit) == manifest['audit_source_sha256'] and positions == manifest['audit_positions'], 'Audit source differs')
        audit_path = Path(*AUDIT_MODULE.split('.')).with_suffix('.lean')
        (project / audit_path).write_bytes(audit)
        stdout = run('named-type-axiom-audit', [lean, *FLAGS, '--root=.', '-o', audit_path.with_suffix('.olean'), audit_path], project)
        messages = [json.loads(line) for line in stdout.splitlines() if line.strip()]
        require(len(messages) == 68, 'Expected exactly 34 type/axiom pairs')
        by_line = {}
        for message in messages:
            require(message['severity'] == 'information' and message['pos']['column'] == 0
                    and Path(message['fileName']).name == audit_path.name, 'Unexpected named-audit diagnostic')
            by_line.setdefault(message['pos']['line'], []).append(message['data'])
        for item in positions:
            require(len(by_line.get(item['type_line'], [])) == 1 and len(by_line.get(item['axiom_line'], [])) == 1,
                    'Missing or duplicate named audit position')
            raw_type = by_line[item['type_line']][0]
            require(raw_type.split(' :', 1)[0].lstrip('@') == item['name'], 'Type report names wrong declaration')
            raw_axioms = by_line[item['axiom_line']][0].strip()
            receipt['named_audits'][item['name']] = {'type': raw_type, 'axiom_report': raw_axioms,
                'axioms': parse_axioms(item['name'], raw_axioms),
                'type_line': item['type_line'], 'axiom_line': item['axiom_line']}
        before = {p.relative_to(project).as_posix(): sha(p.read_bytes()) for p in sorted(project.rglob('*')) if p.is_file()}
        receipt['project_files_before_fresh'] = before
        save()
        stdout = run('complete-closure-fresh-kernel', [checker, '--fresh', '--verbose', AUDIT_MODULE], project, timeout=3600)
        require(('replaying ' + AUDIT_MODULE + ' with --fresh') in stdout.decode(), 'Missing exact final fresh replay marker')
        after = {p.relative_to(project).as_posix(): sha(p.read_bytes()) for p in sorted(project.rglob('*')) if p.is_file()}
        require(before == after, 'Source or object changed during fresh replay')
        require(runtime_census() == runtime_objects, 'Runtime objects changed during verification')
        for name, expected in BINARY_HASHES.items():
            require(sha((args.runtime / 'bin' / name).read_bytes()) == expected, 'Runtime binary changed')
        for item in manifest['entries']:
            require(sha((args.repository / item['path']).read_bytes()) == item['sha256'], 'Working source changed during verification')
        receipt['ending_head'] = run('ending-git-head', ['git', 'rev-parse', 'HEAD'], args.repository).decode().strip()
        receipt['head_stable'] = receipt['ending_head'] == receipt['observed_head']
        receipt['fresh_kernel_replay'] = {'module': AUDIT_MODULE, 'complete_selected_closure': True,
            'source_modules': 13, 'contract_modules': 4, 'own_theorems': 17, 'contract_theorems': 17,
            'distinct_named_audits': 34, 'checker_implementation': 'official Lean 4.33.1 leanchecker'}
        for item in receipt['sources']:
            item['state'] = 'accepted_in_fresh_complete_closure'
        receipt['state'] = 'accepted'
    except BaseException as error:
        receipt['state'] = 'failed'
        receipt['failure'] = {'type': type(error).__name__, 'message': str(error)}
        (args.output / 'failure.txt').write_text(traceback.format_exc())
        raise
    finally:
        receipt['finished_utc'] = utc()
        save()
        print(json.dumps({'state': receipt['state'], 'receipt': str(args.output / 'receipt.json'),
                          'receipt_sha256': sha((args.output / 'receipt.json').read_bytes())}), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repository', type=Path, required=True)
    parser.add_argument('--manifest', type=Path, required=True)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--make-manifest', metavar='CHECKPOINT')
    mode.add_argument('--check', action='store_true')
    mode.add_argument('--run', action='store_true')
    parser.add_argument('--runtime', type=Path)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    for key in ['repository', 'manifest', 'runtime', 'output']:
        if getattr(args, key) is not None:
            setattr(args, key, getattr(args, key).resolve())
    if args.make_manifest:
        manifest = make_manifest(args.repository, args.make_manifest)
        require(not args.manifest.exists(), 'Refusing to overwrite an existing frozen manifest')
        args.manifest.write_text(json.dumps(manifest, indent=2) + '\n')
        print(json.dumps({'manifest': str(args.manifest), 'sha256': sha(args.manifest.read_bytes()),
                          'source_checkpoint': args.make_manifest, 'source_count': 13, 'own_theorems': 17}))
    else:
        raw = args.manifest.read_bytes()
        manifest = json.loads(raw)
        require(make_manifest(args.repository, manifest['source_checkpoint']) == manifest, 'Manifest mismatch')
        if args.check:
            print(json.dumps({'check': 'passed', 'manifest_sha256': sha(raw), 'source_checkpoint': manifest['source_checkpoint']}))
        else:
            require(args.runtime is not None and args.output is not None, '--run needs --runtime and --output')
            execute(args, raw)


if __name__ == '__main__':
    main()
