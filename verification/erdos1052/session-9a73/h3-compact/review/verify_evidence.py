"""Independent source-bound receipt and named-module review for the compact helper."""
from pathlib import Path
import datetime
import hashlib
import json
import os
import re
import signal
import subprocess
import time

ROOT = Path.cwd()
OUT = ROOT / 'math-work/verification/erdos1052/session-9a73/h3-compact/review'
PACKET = OUT.parent / 'frontier-checks'
RUNTIME = ROOT / 'lean-runtime/elan/toolchains/leanprover--lean4---v4.33.1/bin'


def digest(path):
    raw = Path(path).read_bytes()
    return {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest()}


manifest = json.loads((PACKET / 'MANIFEST.json').read_text())
summary = json.loads((PACKET / 'summary.json').read_text())
for name, expected in manifest['files'].items():
    assert digest(PACKET / name) == expected, name
assert len(manifest['files']) == 22
sources, objects = {}, {}
for module, info in summary['module_families'].items():
    source = ROOT / info['source_path']
    value = digest(source)
    assert value == {'bytes': info['source_bytes'], 'sha256': info['source_sha256']}, module
    sources[module] = {'path': info['source_path'], **value}
    for name, expected in info['native_family'].items():
        path = source.with_name(name)
        value = digest(path)
        assert value == expected, (module, name)
        objects[str(path.relative_to(ROOT))] = value
for name, expected in summary['runtime_binaries'].items():
    assert digest(RUNTIME / name) == expected, name
for name in ['Composition', 'Adapter']:
    source = ROOT / ('math-work/lemmas/H3ResidualF2f3/' if name == 'Composition' else
                     'math-work/lemmas/H3SegmentedF2f3/') / (name + '.lean')
    assert digest(OUT / 'inputs' / (name + '.lean')) == digest(source)

receipts = {}
for name in summary['verified_commands']:
    record = json.loads((PACKET / f'{name}.json').read_text())
    assert record['exit_code'] == 0 and not record['timed_out']
    assert record['peak_rss_kib'] <= 3500 * 1024
    for stream in ['stdout', 'stderr']:
        assert digest(PACKET / f'{name}.{stream}') == {
            'bytes': record[stream + '_bytes'], 'sha256': record[stream + '_sha256']}
    assert record['stderr_bytes'] == 0
    receipts[name] = {'receipt_sha256': digest(PACKET / f'{name}.json')['sha256'],
                      **record}
axioms = {}
for line in (PACKET / 'audit-final.stdout').read_text().splitlines():
    message = json.loads(line)
    assert message['severity'] == 'information'
    match = re.fullmatch(r"'E1052Session9a73\.(\w+)' depends on axioms: \[(.*?)\]",
                         message['data'], re.S)
    assert match
    names = [part.strip() for part in match.group(2).split(',')]
    assert names == ['propext', 'Classical.choice', 'Quot.sound']
    axioms[match.group(1)] = names
assert set(axioms) == set(['rebuild', 'rebuild_of_child_split', 'cachedFrontier_eq',
    'frontierResidual_initial', 'frontierResidual_terminal', 'checkFrontierSegment_sound',
    'checkFrontierSegment_preserves_residual', 'checkCachedFrontierSegment_eq',
    'checkCachedFrontierSegment_preserves_residual'])
source = (ROOT / 'math-work/lemmas/E1052Session9a73/Frontier.lean').read_text()
assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b|set_option', source)
signatures = {match.group(1): ' '.join(match.group(2).split())
              for match in re.finditer(r'^theorem\s+(\w+)\s*(.*?)\s*:=', source, re.M | re.S)}
assert len(signatures) == 8
base_path = OUT.parent / 'logs/base-kernel-measured.json'
base = json.loads(base_path.read_text())
assert base['exit_code'] == 0 and not base['timed_out'] and not base['memory_limit_hit']
assert base['max_rusage_rss_bytes'] <= 3500 * 1024 ** 2
assert base['source_before'] == base['source_after']
for stream in ['stdout', 'stderr']:
    assert digest(base_path.with_suffix('.' + stream)) == {
        key: base[stream][key] for key in ['bytes', 'sha256']}

environment = os.environ.copy()
environment.update(PATH=str(RUNTIME) + os.pathsep + environment.get('PATH', ''),
    LEAN_NUM_THREADS='1', LEAN_IMPORT_WORKERS='1',
    LEAN_PATH=':'.join(str(ROOT / path) for path in ['e1052-build', 'math-work', 'frontier-agent']))
replays = []
for label, module in [('independent-kernel-frontier-final', 'lemmas.E1052Session9a73.Frontier'),
                      ('independent-kernel-audit-final', 'Audit')]:
    paths = {name: OUT / f'{label}.{name}' for name in ['stdout', 'stderr']}
    assert not any(path.exists() for path in paths.values())
    before = {path: digest(ROOT / path) for path in objects}
    started = datetime.datetime.now(datetime.timezone.utc).isoformat()
    clock, timed_out = time.monotonic(), False
    argv = [str(RUNTIME / 'leanchecker'), '-v', module]
    with paths['stdout'].open('wb') as stdout, paths['stderr'].open('wb') as stderr:
        process = subprocess.Popen(argv, cwd=ROOT, env=environment,
            stdout=stdout, stderr=stderr, start_new_session=True)
        while True:
            waited, status, usage = os.wait4(process.pid, os.WNOHANG)
            if waited:
                process.returncode = os.waitstatus_to_exitcode(status)
                break
            if time.monotonic() - clock > 300:
                timed_out = True
                os.killpg(process.pid, signal.SIGKILL)
                _, status, usage = os.wait4(process.pid, 0)
                process.returncode = os.waitstatus_to_exitcode(status)
                break
            time.sleep(.05)
    after = {path: digest(ROOT / path) for path in objects}
    assert before == after == objects
    record = {'argv': argv, 'module': module, 'cwd': str(ROOT), 'started_at': started,
        'elapsed_seconds': time.monotonic() - clock, 'exit_code': process.returncode,
        'timed_out': timed_out, 'peak_rss_kib': usage.ru_maxrss,
        'native_objects_unchanged_before_after': True,
        'stdout': digest(paths['stdout']), 'stderr': digest(paths['stderr']),
        'scope': 'named-module replay; no fresh import-graph replay',
        'memory_policy': 'wait4 per-child peak checked after exit against 3500 MiB; no hard sampled RSS cap'}
    assert record['exit_code'] == 0 and not timed_out and usage.ru_maxrss <= 3500 * 1024
    assert record['stderr']['bytes'] == 0
    assert paths['stdout'].read_text() == f'replaying {module}\n'
    replays.append(record)

report = {
    'schema_version': 1, 'session_id': 'sess-20261214-0600-9a73',
    'claim_commit': 'fc7c7b9363f64bda86d0a2c7dda67f3f5114e437',
    'reviewer': 'independent subagent audit_prs',
    'reviewed_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'result': 'PASS_HELPER_ONLY', 'scope': 'h3_compact_frontier_reconstruction_9a73',
    'source_sha256': sources['lemmas.E1052Session9a73.Frontier']['sha256'],
    'source_bindings': sources, 'native_object_bindings': objects,
    'runtime_binaries': summary['runtime_binaries'], 'lean_version': summary['lean_version'],
    'packet': {'path': str(PACKET.relative_to(ROOT)), 'manifest': digest(PACKET / 'MANIFEST.json'),
               'summary': digest(PACKET / 'summary.json'), 'authenticated_members': 22},
    'theorem_signatures': signatures, 'literal_contract_examples': 2,
    'named_axiom_reports': axioms, 'authenticated_author_receipts': receipts,
    'independent_named_kernel_replays': replays,
    'semantic_review': {
        'original_semantics': 'Composition and Adapter hashes match the frozen ledger and immutable claim commit. residual calls original WitegPricesRun.decode; advance uses original action, code%9/code/9, state fields and decremented depths. Frontier replaces no original definition.',
        'right_siblings': 'Each recursive step appends children.drop(index+1) after the selected child pending work, in original order with original decremented depth. rebuild_of_child_split proves this exact list equality for arbitrary left/child/right lists.',
        'earlier_siblings': 'A path describes an endpoint after earlier siblings but supplies no proof they were solved. Full advance equality independently certifies each movement to a reconstructed endpoint; unsolved earlier work cannot silently vanish from an established incoming frontier.',
        'bad_paths': 'Nonempty traversal at depth0/none state, failed/done ancestor action, out-of-bounds child, or recursive failure rejects. Empty path still denotes its supplied root, even if invalid; original residual/positive-fuel advance rejects invalid work. Fuel0 may preserve a failed residual without proving acceptance.',
        'none_vs_empty': 'Outer path none denotes terminal some[]. Outer some[] denotes initial some[root]. Failed reconstruction is outer result none and checkFrontierSegment rejects either invalid endpoint.',
        'full_remaining_code': 'decide checks advance(...)=some(final,finishCode). Inherited constructive equality compares every lower/tag/ratio numerator/ratio denominator, every item depth, all siblings and the exact remaining Nat code; no hashes, subsets or counts substitute for equality.',
        'strong_contract': 'checkFrontierSegment_sound returns both successful frontier reconstructions and the full advance equality, not merely a possibly vacuous none=none residual equality.',
        'residual_preserved': 'Residual-preservation theorem invokes frozen advance_preserves_residual with those witnesses. Cached wrapper proofs use only original forceConfig/forcePacket/withTable equalities, retaining exact price and configuration.',
        'no_weakening': 'The generic helper neither assumes target truth nor proves arbitrary paths reachable. Row841 still requires chaining from some[] with original root/code to none with finishCode0 and all original configuration validity/positivity/cutoff/denominator guards.',
        'no_shortcuts': 'Frontier has no sorry/admit/custom axiom/native_decide/unsafe/extern/implemented_by/set_option. Eight public theorem signatures and two exact contracts are explicit; all nine named audits report exactly propext, Classical.choice, Quot.sound.'},
    'runner_review': {
        'run_bounded_py': digest(OUT.parent / 'run_bounded.py'),
        'policy': 'Source commands use -j1 -M3500. Wrapper sets LEAN_NUM_THREADS=1/LEAN_IMPORT_WORKERS=1, actual wall timeout300, CPU rlimit300/301, process-group kill and output32MiB check. Proc RSS sampling was unavailable (peak0). Linux getrusage(RUSAGE_CHILDREN).ru_maxrss is checked after exit. One command is spawned per invocation; this is an observed per-child high-water acceptance gate, not hard aggregate process-tree memory enforcement.',
        'author_recorder': 'run_record.py uses actual per-child wait4 RSS, wall timeout300 and post-exit3500MiB gate. Four author final peaks and two independent replay peaks are below the limit. No sampled/hard RSS or address-space cap is asserted.',
        'early_compile_receipts': 'Older base/residual/adapter compiler receipts have sample0 and no rusage field: they prove strict compilation/source binding, not a measured RSS bound.',
        'preparatory_failures': 'base-kernel/base-kernel-one-thread exited-6 with failed-to-create-thread diagnostics under address-space limit3670016000. These remain failed diagnostics. Removing the VA cap yields the measured successful fresh base replay; Lean VA reservation is a plausible explanation, not evidence of excess RSS.',
        'measured_base_kernel': {'receipt': str(base_path.relative_to(ROOT)), **digest(base_path),
            'exit_code': 0, 'elapsed_seconds': base['elapsed_seconds'],
            'max_rusage_rss_bytes': base['max_rusage_rss_bytes'], 'fresh': True,
            'source_and_streams_authenticated': True, 'sampled_rss_available': False},
        'graph_scope': 'Helper/audit calls replay named modules only. Root separately recorded --fresh PureNumericDefault; no blanket complete-import-graph fresh replay or stock verdict is asserted.'},
    'preserved_diagnostics': summary['diagnostic_history'],
    'failed_intermediate_source_versions_not_bound': True,
    'review_attempt_diagnostic': {'stderr': digest(OUT / 'independent-kernel-frontier.stderr'),
        'reason': 'First independent replay lacked runtime PATH, so leanchecker could not launch lean. Raw failure retained and excluded from acceptance; final named replays correct PATH.'},
    'input_copy_note': 'Root sparse checkout temporarily removed read-only Composition/Adapter sources during this review. Copies from immutable fc7c7b9 are retained in review/inputs; restored original paths and copied bytes agree with frozen hashes.',
    'acceptance': {'helper_proved': True, 'strict_source': True, 'two_exact_contracts': True,
        'nine_standard_axiom_reports': True, 'independent_named_native_replays': True,
        'row841_proved': False, 'registered_H3_proved': False, 'stock_verdict': None},
    'remaining_action': 'Checkpoint this proved generic helper; verify exact literal segments and compose the unchanged original row841 target before claiming any row or H3 completion.'}
report['review_program'] = digest(__file__)
destination = OUT / 'independent-review.json'
assert not destination.exists()
destination.write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
print(json.dumps({'path': str(destination), **digest(destination), 'result': report['result'],
    'replays': [{k: item[k] for k in ['module', 'exit_code', 'elapsed_seconds', 'peak_rss_kib']}
                for item in replays]}))
