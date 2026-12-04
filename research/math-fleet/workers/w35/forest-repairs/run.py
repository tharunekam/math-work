#!/usr/bin/env python3
"""Check the exact, reviewed forest workbench sources against pinned Mathlib."""
import argparse
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
import re
from pathlib import Path
import subprocess
import sys


WORKER="research/math-fleet/workers/w35/"
ROOT=WORKER+"forest-repairs/"
WORKFLOW=".github/workflows/math-fleet-w35-forest-repairs.yml"
SHARED={"helper_verify.py":"6edcc71c6024893495dca7c4599d4cc9391a01bde3f438c049414a682f156765",
        "verify.py":"88cf2d8c64145eb7e2a767fc723ef441c5913c9a13af4f5bd4e8bd590c73c403"}
MODULE="OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1"

SPECS_SHA256="611263c8a6db4dedcacf9c24c9c0cf7dbce021a814d98ca6d6e2a73934413c9e"
SIGNATURES_SHA256="736bc7b84ad571cb00a74d52f66c6bf89edbc1c199d90cfbf90974e0e5afd29a"

def load(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def restore_generated_configuration(V,formal,results):
    """Restore only our recorded generated lakefile, retaining compiled caches."""
    changed=V.git(formal,"diff","--name-only","HEAD","--").splitlines()
    if not changed:
        return
    V.require(changed==["lakefile.toml"],"unexpected tracked runtime changes; refusing cleanup")
    configuration=results/"configured-lakefile.toml"
    V.require(configuration.exists() and (formal/"lakefile.toml").read_bytes()==configuration.read_bytes(),
              "runtime configuration differs from this stage's recorded generated file")
    V.require(V.git(formal,"rev-parse","HEAD")==V.FORMAL,"runtime revision changed before cleanup")
    original=subprocess.check_output(["git","-C",str(formal),"show",V.FORMAL+":lakefile.toml"])
    before=V.sha256((formal/"lakefile.toml").read_bytes())
    (formal/"lakefile.toml").write_bytes(original)
    V.require(not V.git(formal,"diff","--name-only","HEAD","--"),"runtime cleanup did not restore clean tracked state")
    V.write_json(results/"runtime-configuration-restored.json",{
        "path":"lakefile.toml","formal_commit":V.FORMAL,
        "generated_sha256":before,"restored_sha256":V.sha256(original),
        "method":"restore only exact recorded generated configuration from pinned Git blob",
        "compiled_caches_retained":True})


def inspect_frozen_forest(H, source, item):
    """Inspect only a source whose *entire byte identity* is independently pinned."""
    V = H.V
    code = H.masked_source(source)
    forbidden = (r'\b(?:sorry|admit|axiom|unsafe|native_decide|elab|macro|syntax|initialize|'
                 r'builtin_initialize|run_tac|run_cmd|run_meta|run_elab|attribute|opaque|'
                 r'instance|class|coinductive|partial|extern|implemented_by|'
                 r'compiler_ir|command_elab|set_option_in|terminationBy?)\b')
    V.require(not re.search(forbidden, code), 'unsupported declaration or proof shortcut in frozen forest source')
    V.require(not re.search(r'(?m)^\s*#', code), 'candidate source may not emit commands')
    imports = re.findall(r'(?m)^import ([A-Za-z0-9_.]+)\s*$', code)
    V.require(imports == item['imports'] and MODULE in imports, 'unexpected exact import list')
    scopes, found = [], []
    for line in code.splitlines():
        if not line or line[0].isspace():
            continue
        declaration = re.match(r'(?:(noncomputable) )?(def|theorem|lemma|abbrev|structure|inductive)\s+([A-Za-z][A-Za-z0-9_.\']*)\b', line)
        if declaration:
            noncomputable, kind, name = declaration.groups()
            namespace = '.'.join(x[1] for x in scopes if x[0] == 'namespace')
            V.require(namespace in item['namespaces'], 'declaration outside the exact frozen namespaces')
            found.append({'kind': ('noncomputable ' if noncomputable else '') + kind, 'name': namespace + '.' + name})
            continue
        if match := re.fullmatch(r'namespace\s+([A-Za-z0-9_.]+)\s*', line):
            scopes.append(('namespace', match.group(1)))
        elif match := re.fullmatch(r'section(?:\s+([A-Za-z0-9_]+))?\s*', line):
            scopes.append(('section', match.group(1) or ''))
        elif match := re.fullmatch(r'end(?:\s+([A-Za-z0-9_.]+))?\s*', line):
            V.require(bool(scopes), 'unmatched end')
            _, name = scopes.pop()
            V.require(not match.group(1) or match.group(1) == name, 'scope closure mismatch')
        elif line.startswith('set_option '):
            V.require(bool(re.fullmatch(r'set_option (?:maxRecDepth|maxHeartbeats) [0-9]+(?: in)?\s*', line)),
                      'unexpected option in reviewed source')
        else:
            V.require(bool(re.match(r'(?:import|open|variable|variables)\b', line)) or (item['name']=='ForestBridgeV2' and line=='include h hx hLx hmin'),
                      'unexpected top-level forest command: ' + line[:80])
    V.require(not scopes and found == item['declaration_kinds'], 'ordered forest declaration inventory differs')
    expected = item['declarations']
    V.require([f['name'] for f in found] == expected and len(set(expected)) == len(expected),
              'incomplete or duplicate forest declaration identity')
    return MODULE, expected


def make_profile(H, telemetry, selected_name, signatures, specs):
    V = H.V

    def validate(packet):
        V.require(packet['schema_version'] == 1 and packet['scope'] == 'forest_repairs_only', 'wrong workbench manifest')
        V.require(all(packet.get(k) is False for k in ('official_checked', 'target_complete', 'upstream_merged')),
                  'workbench does not certify the catalogue target')
        V.require(packet['checker_commit'] == V.CHECKER and packet['formal_commit'] == V.FORMAL, 'wrong canonical pins')
        V.require(packet['shared_engine_sha256'] == SHARED and packet['resource_policy'] == telemetry.RESOURCE_POLICY,
                  'wrong engine or resource policy')
        V.require(packet['control_gate'] == {'run': 47437625840, 'artifact': 15896508854, 'sha256': '9ce4d6d3d28f73ad05265580dad608ba78859b7f3f6fbe37b2c07eadeec3c45f', 'status': 'STAGE_CHECKED', 'name': 'ControlS00'}, 'known-good ControlS00 receipt changed')
        V.require(packet['stages'] == specs['stages'], 'manifest differs from the exact source inventory')
        selected = [s for s in packet['stages'] if s['name'] == selected_name]
        V.require(len(selected) == 1 and selected[0]['source'] == ROOT + 'sources/' + selected_name + '.lean',
                  'unknown or ambiguous workbench stage')
        item = selected[0]
        V.require(item['required_module'] == MODULE and 0 < item['bytes'] <= 524288,
                  'wrong canonical ancestor or source-size ceiling')
        V.require(set(item['public_guard_names']) <= set(item['declarations']) and
                  all(n in signatures for n in item['public_guard_names']), 'missing interface guard')
        return selected

    def inspect(source, item):
        data = source.encode()
        V.require(len(data) == item['bytes'] and V.sha256(data) == item['sha256'], 'frozen source bytes differ')
        return inspect_frozen_forest(H, source, item)

    def stage(source, item):
        guards = '\n'.join('example : ' + signatures[name] + ' :=\n  @_root_.' + name + '\n'
                           for name in item['public_guard_names'])
        return H.append_axiom_audit(source.rstrip() + '\n\n' + guards, item['declarations'])

    return {'kind': 'forest_repairs', 'collection': 'forest_repairs_stages', 'scope': 'forest_repairs_only',
            'identity_key': 'name', 'manifest': ROOT + 'manifest.json', 'workflow': WORKFLOW,
            'extra_tools': [ROOT + n for n in ('run.py', 'telemetry.py', 'signatures.json', 'origin.json',
                            'specs.json', 'warmup.py', 'canonical-cache.json', 'canonical-cache.tar.gz')],
            'validate': validate, 'inspect': inspect, 'stage': stage}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('evidence', 'checker', 'formal', 'results', 'shared-dir'):
        parser.add_argument('--' + name, type=Path, required=True)
    parser.add_argument('--stage', required=True)
    args = parser.parse_args()
    evidence, checker, formal, results, shared = [p.resolve() for p in
        (args.evidence, args.checker, args.formal, args.results, args.shared_dir)]
    results.mkdir(parents=True, exist_ok=True)
    assert shared == evidence / (WORKER + 'hosted')
    for filename, expected in SHARED.items():
        assert hashlib.sha256((shared / filename).read_bytes()).hexdigest() == expected
    H = load('w35_forest_shared_helper', shared / 'helper_verify.py')
    V = H.V
    tb = V.safe_file(evidence, ROOT + 'telemetry.py')
    telemetry = load('w35_forest_telemetry', tb)
    specs_path = V.safe_file(evidence, ROOT + 'specs.json')
    signature_path = V.safe_file(evidence, ROOT + 'signatures.json')
    V.require(V.sha256(specs_path.read_bytes()) == SPECS_SHA256 and
              V.sha256(signature_path.read_bytes()) == SIGNATURES_SHA256,
              'fixed workbench inventory or type guards changed')
    specs, signatures = V.read_json(specs_path), V.read_json(signature_path)
    profile = make_profile(H, telemetry, args.stage, signatures, specs)
    budget = 1800 if args.stage == 'ForestBridgeV2' else 900
    meter = telemetry.Instrumentation(V.invoke, results, compile_seconds=budget,
                                      compile_prefix='forest_repairs-')
    V.invoke = meter
    meter.install_signal_receipts()
    original = sys.argv
    try:
        sys.argv = [str(Path(__file__)), '--evidence', str(evidence), '--checker', str(checker),
                    '--formal', str(formal), '--results', str(results), '--manifest', ROOT + 'manifest.json']
        code = H.main(profile)
        restore_generated_configuration(V, formal, results)
        outcome = V.read_json(results / 'result.json')
        accepted = code == 0 and outcome.get('forest_repairs_stages_checked') is True
        V.write_json(results / 'workbench-stage.json', {'stage': args.stage, 'status': 'STAGE_CHECKED' if accepted else 'UNVERIFIED',
                     'known_good_control': False, 'engine_exit_code': code, 'engine_status': outcome['status'],
                     'official_checked': False, 'target_complete': False, 'upstream_merged': False,
                     'compile_timeout_seconds': budget, 'resource_policy': telemetry.RESOURCE_POLICY,
                     'recorded_at': datetime.now(timezone.utc).isoformat()})
        return code
    finally:
        sys.argv = original
        meter.restore_signal_handlers()
        rows = [V.sha256(p.read_bytes()) + '  ' + p.relative_to(results).as_posix()
                for p in sorted(results.rglob('*')) if p.is_file() and p.name != 'SHA256SUMS']
        (results / 'SHA256SUMS').write_text('\n'.join(rows) + '\n')


if __name__ == '__main__':
    raise SystemExit(main())


