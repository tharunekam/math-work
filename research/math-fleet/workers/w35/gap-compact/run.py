#!/usr/bin/env python3
"""Validate the unconditional compact gap helper with the unchanged pinned helper engine."""
import argparse
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import sys


WORKER = "research/math-fleet/workers/w35/"
ROOT = WORKER + "gap-compact/"
WORKFLOW = ".github/workflows/math-fleet-w35-gap-compact-check.yml"
SHARED = {
    "helper_verify.py": "6edcc71c6024893495dca7c4599d4cc9391a01bde3f438c049414a682f156765",
    "verify.py": "88cf2d8c64145eb7e2a767fc723ef441c5913c9a13af4f5bd4e8bd590c73c403",
}
MODULE = "OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1"
SOURCE_HASH = "0fa74cdc99aa9cc3c1ed2937b69d034909d1539ade7d557fb603901b55c4b3f5"
SOURCE_BYTES = 87576
DECLARATION_HASH = "e2ef0a4f8e251b2b3ee4eac31092202f6a15f2dc9807046c86d428562e4abe18"
SIGNATURE_HASH = "f80616c6267e42d9247cdc66ed513dc84495dffc6760e399826c17dd3bd83345"
CONTROL_HASH = "78252bf489ecf60eef794cf800c3e5d57e6e8df8fbc190e550562ce820621c97"

def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def make_profile(H, telemetry, declarations, signatures):
    V = H.V
    ordered = [d['name'] for d in declarations]

    def validate(packet):
        V.require(packet.get('schema_version') == 1 and packet['scope'] == 'compact_gap_helper_only', 'wrong manifest')
        V.require(all(packet.get(k) is False for k in ('official_checked', 'target_complete', 'upstream_merged')),
                  'compact gap helper is not the catalogue target')
        V.require(packet['target_id'] == H.TARGET and packet['checker_commit'] == V.CHECKER and
                  packet['formal_commit'] == V.FORMAL, 'wrong target context or pinned revision')
        V.require(packet['resource_policy'] == telemetry.RESOURCE_POLICY and packet['shared_engine_sha256'] == SHARED,
                  'incorrect physical resource guard or shared checker')
        V.require(packet['compile_timeout_seconds'] == 1800 and packet['max_source_bytes'] == 524288, 'wrong limits')
        gate = packet['control_gate']
        V.require(gate['status'] == 'CONTROL_S00_ACCEPTED' and gate['stage'] == 'ControlS00' and
                  gate['source_sha256'] == CONTROL_HASH and isinstance(gate['run_id'], int) and gate['run_id'] > 0
                  and isinstance(gate['artifact_id'], int) and gate['artifact_id'] > 0 and
                  bool(re.fullmatch(r'[0-9a-f]{64}', gate['artifact_sha256'] or '')),
                  'actual known-good ControlS00 acceptance has not been recorded')
        V.require(len(packet['helpers']) == 1, 'one exact unconditional candidate is required')
        [item] = packet['helpers']
        V.require(item['name'] == 'SquarefreeGapCases' and item['source'] == ROOT + 'SquarefreeGapCases.lean'
                  and item['sha256'] == SOURCE_HASH and item['bytes'] == SOURCE_BYTES and
                  item['required_module'] == MODULE and item['declarations'] == ordered and
                  item['guard_names'] == list(signatures), 'different exact gap candidate')
        return [item]

    def inspect(source, item):
        data = source.encode()
        V.require(len(data) == SOURCE_BYTES and V.sha256(data) == SOURCE_HASH, 'frozen compact source changed')
        code = H.masked_source(source)
        V.require(not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide|elab|macro|syntax|initialize|'
                                r'builtin_initialize|run_tac|run_cmd|run_meta|run_elab|attribute|opaque|'
                                r'instance|partial|extern|implemented_by|compiler_ir|command_elab)\b', code),
                  'unapproved source shortcut')
        V.require(not re.search(r'(?m)^\s*#', code), 'candidate emits a command')
        V.require(re.findall(r'(?m)^import ([A-Za-z0-9_.]+)\s*$', code) == [MODULE], 'wrong import')
        scopes, found = [], []
        for line in code.splitlines():
            if not line or line[0].isspace():
                continue
            if mt := re.fullmatch(r'namespace ([A-Za-z0-9_.]+)\s*', line):
                V.require(mt.group(1) in {'OMA.W35', 'OMA.W35.HargraveGap'}, 'unexpected namespace')
                scopes.append(('namespace', mt.group(1)))
            elif mt := re.fullmatch(r'section ([A-Za-z0-9_]+)\s*', line):
                scopes.append(('section', mt.group(1)))
            elif mt := re.fullmatch(r'end(?:\s+([A-Za-z0-9_.]+))?\s*', line):
                V.require(bool(scopes), 'unmatched end')
                _, name = scopes.pop()
                V.require(not mt.group(1) or name == mt.group(1), 'scope closure mismatch')
            elif mt := re.match(r"(def|theorem|structure|inductive) ([A-Za-z][A-Za-z0-9_.']*)\b", line):
                namespace = '.'.join(n for kind, n in scopes if kind == 'namespace')
                found.append({'kind': mt.group(1), 'name': namespace + '.' + mt.group(2)})
            elif line.startswith('set_option '):
                V.require(bool(re.fullmatch(r'set_option maxRecDepth (?:100000|1000000) in\s*', line)),
                          'unsupported certificate source option')
            else:
                V.require(bool(re.match(r'(?:import|open|variable)\b', line)) or line == 'include h hx hLx hmin',
                          'unlisted top-level command: ' + line[:80])
        V.require(not scopes and found == declarations and len(ordered) == len(set(ordered)) == 85,
                  'named declaration kinds, order or count changed')
        return MODULE, ordered

    def stage(source, item):
        guards = '\n'.join('example : ' + typ + ' :=\n  @_root_.' + name + '\n' for name, typ in signatures.items())
        return H.append_axiom_audit(source.rstrip() + '\n\n' + guards, ordered)

    return {'kind': 'compact_gap', 'collection': 'compact_gap_helpers', 'scope': 'compact_gap_helper_only',
            'identity_key': 'name', 'manifest': ROOT + 'manifest.json', 'workflow': WORKFLOW,
            'extra_tools': [ROOT + n for n in ('run.py', 'telemetry.py', 'declarations.json', 'signatures.json',
                            'origin.json', 'warmup.py', 'canonical-cache.json', 'canonical-cache.tar.gz')],
            'validate': validate, 'inspect': inspect, 'stage': stage}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('evidence', 'checker', 'formal', 'results', 'shared-dir'):
        parser.add_argument('--' + name, type=Path, required=True)
    args = parser.parse_args()
    evidence, checker, formal, results, shared = [p.resolve() for p in
        (args.evidence, args.checker, args.formal, args.results, args.shared_dir)]
    results.mkdir(parents=True, exist_ok=True)
    assert shared == evidence / (WORKER + 'hosted')
    for name, expected in SHARED.items():
        assert hashlib.sha256((shared / name).read_bytes()).hexdigest() == expected
    H = load('w35_compact_gap_helper', shared / 'helper_verify.py')
    V = H.V
    telemetry = load('w35_compact_gap_telemetry', V.safe_file(evidence, ROOT + 'telemetry.py'))
    dp = V.safe_file(evidence, ROOT + 'declarations.json')
    sp = V.safe_file(evidence, ROOT + 'signatures.json')
    V.require(V.sha256(dp.read_bytes()) == DECLARATION_HASH and V.sha256(sp.read_bytes()) == SIGNATURE_HASH,
              'fixed declarations or external type guards changed')
    declarations, signatures = V.read_json(dp), V.read_json(sp)
    profile = make_profile(H, telemetry, declarations, signatures)
    meter = telemetry.Instrumentation(V.invoke, results, compile_seconds=1800, compile_prefix='compact_gap-')
    meter.install_signal_receipts()
    V.invoke = meter
    original = sys.argv
    try:
        sys.argv = [str(Path(__file__)), '--evidence', str(evidence), '--checker', str(checker),
                    '--formal', str(formal), '--results', str(results), '--manifest', ROOT + 'manifest.json']
        code = H.main(profile)
        out = V.read_json(results / 'result.json')
        passed = code == 0 and out.get('compact_gap_helpers_checked') is True
        V.write_json(results / 'compact-gap-result.json', {'status': 'UNCONDITIONAL_GAP_HELPER_CHECKED' if passed else 'UNVERIFIED',
                     'full_compact_gap_helper_checked': passed, 'scope': 'compact_gap_helper_only',
                     'official_checked': False, 'target_complete': False, 'upstream_merged': False,
                     'principal_signature_guards': list(signatures), 'audited_named_declarations': 85 if passed else None,
                     'resource_policy': telemetry.RESOURCE_POLICY, 'recorded_at': datetime.now(timezone.utc).isoformat()})
        return code
    finally:
        sys.argv = original
        meter.restore_signal_handlers()
        rows = [V.sha256(f.read_bytes()) + '  ' + f.relative_to(results).as_posix()
                for f in sorted(results.rglob('*')) if f.is_file() and f.name != 'SHA256SUMS']
        (results / 'SHA256SUMS').write_text('\n'.join(rows) + '\n')


if __name__ == '__main__':
    raise SystemExit(main())

