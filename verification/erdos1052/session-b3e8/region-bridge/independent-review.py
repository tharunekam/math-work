#!/usr/bin/env python3
"""Independent source/contract/control review; this file does not launch Lean."""
import ast
import hashlib
import importlib.util
import json
import re
from pathlib import Path
import yaml

HERE = Path(__file__).resolve().parent
WORK = HERE.parent
PACKAGE = WORK / 'region-bridge-gate-b3e8'
ACTUAL = WORK / 'prefix-actual-review-b3e8/base/text'

def meta(b):
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()}

driver_b, workflow_b, manifest_b = ((PACKAGE / n).read_bytes() for n in ['check.py', 'workflow.yml', 'gate-manifest.json'])
driver = driver_b.decode()
manifest = json.loads(manifest_b)
assert meta(driver_b)['git_blob'] == 'c131578bb62cba0d0c7e6b6154eeeffa62a68d7c'
base_b = (ACTUAL / 'check.py').read_bytes()
assert meta(base_b)['git_blob'] == '534a46e45bcab40a9ec9b314ae993fbe7c36b696'
base = base_b.decode()
base_funcs = {n.name: n for n in ast.parse(base).body if isinstance(n, ast.FunctionDef)}
new_funcs = {n.name: n for n in ast.parse(driver).body if isinstance(n, ast.FunctionDef)}
assert set(base_funcs) - set(new_funcs) == {'literal_contract'}
assert not (set(new_funcs) - set(base_funcs))
unchanged = sorted(k for k in new_funcs if ast.dump(new_funcs[k]) == ast.dump(base_funcs[k]))
assert len(unchanged) == 17
assert set(new_funcs) - set(unchanged) == {'source', 'check', 'collect'}
for name in unchanged:
    assert ast.get_source_segment(driver, new_funcs[name]) == ast.get_source_segment(base, base_funcs[name])
old_loop = next(n for n in base_funcs['check'].body if isinstance(n, ast.For))
new_loop = next(n for n in new_funcs['check'].body if isinstance(n, ast.For))
# The first loop checks executable identity; both that loop and the complete
# compile/audit/kernel/object-hash loop are unchanged from the accepted gate.
old_loops = [n for n in base_funcs['check'].body if isinstance(n, ast.For)]
new_loops = [n for n in new_funcs['check'].body if isinstance(n, ast.For)]
assert len(old_loops) == len(new_loops) == 2
assert [ast.dump(n) for n in old_loops] == [ast.dump(n) for n in new_loops]
old_transport = ast.get_source_segment(base, base_funcs['collect']).split('    payload, index = {}, {}\n', 1)[1]
new_transport = ast.get_source_segment(driver, new_funcs['collect']).split('    payload, index = {}, {}\n', 1)[1]
assert new_transport.replace('e1052-region-bridge', 'e1052-conditional-suffix').replace('H3_REGION_BRIDGE', 'H3_CONDITIONAL_SUFFIX') == old_transport

for name, record in manifest['package_files'].items():
    assert meta((PACKAGE / name).read_bytes()) == record, name
assert meta(workflow_b)['sha256'] == manifest['workflow_sha256']
assert (PACKAGE / 'H3ConditionalSuffixB3e8.lean').read_bytes() == (ACTUAL / 'modules/H3ConditionalSuffixB3e8.lean').read_bytes()
bridge = (PACKAGE / 'RegionBridgeB3e8.lean').read_bytes()
assert meta(bridge)['git_blob'] == '610f58cae0e82af432fadf4b4262845656d07f88'
canonical = (ACTUAL / 'canonical-sources/R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1.lean').read_bytes()
assert meta(canonical) == manifest['canonical_parent_binding']
spec = importlib.util.spec_from_file_location('regional_guard_constructor', PACKAGE / 'build_guard.py')
builder = importlib.util.module_from_spec(spec)
spec.loader.exec_module(builder)
guard, guard_manifest = builder.generate(canonical, bridge)
assert guard == (PACKAGE / 'RegionBridgeTypeGuardB3e8.lean').read_bytes()
assert guard_manifest == json.loads((PACKAGE / 'guard-source.json').read_bytes())
assert meta(guard)['git_blob'] == '1dacf690a2176a6b070c909839d995c49c06f751'
body = re.search(r'def H3 : Prop := ([\s\S]*?)\n\n/--', canonical.decode()).group(1)
regional = body.replace('∀ n w z s : ℕ, ', '∀ n w z s : ℕ, region w → ', 1)
guard_text = guard.decode()
assert guard_text.count('(' + body + ') := rfl') == 1
assert guard_text.count(regional) == 2
assert 'set_option autoImplicit false' in guard_text
guard_decls = re.findall(r'(?m)^theorem (\w+)', guard_text)
assert guard_decls == ['original_H3_definition', 'regional_search_definition',
                       'pointwise_cover_contract', 'regional_search_contract',
                       'registered_from_rejected_contract', 'registered_from_rows_contract']
assert '∀ w : Nat, region w → 2626 ≤ w → w ≤ 24989 → w.Prime → w % 4 = 1 →' in guard_text
assert 'WitegMaskTables.kept w = false' in guard_text
assert 'w ∈ _root_.WitegRejectedCover.ordinaryRows →' in guard_text
assert 'w ∈ _root_.WitegRejectedCover.sixHoleRows →' in guard_text
assert '(_root_.WitegForest.searchMode w 53 .ordinary).unresolved = 0' in guard_text
assert '(_root_.WitegForest.searchMode w 53 .sixHoles).unresolved = 0' in guard_text
assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b', re.sub(r'/-[\s\S]*?-/', '', guard_text))
audits = re.findall(r'(?m)^#print axioms (\S+)$', guard_text)
assert audits == manifest['required_axiom_reports']['RegionBridgeTypeGuardB3e8']
assert len(audits) == len(set(audits)) == 11
assert len(manifest['required_axiom_reports']['H3ConditionalSuffixB3e8']) == 5
assert manifest['required_axiom_reports']['RegionBridgeB3e8'] == []
assert sum(map(len, manifest['required_axiom_reports'].values())) == manifest['required_named_axiom_reports'] == 16
assert manifest['compile_order'] == ['H3ConditionalSuffixB3e8', 'RegionBridgeB3e8', 'RegionBridgeTypeGuardB3e8']
assert manifest['verified_prefix_commit'] == 'ab2c89cdaefefead0c0eb674a718757d1d0bbbfa'
assert manifest['verified_prefix_actual_gate']['run_id'] == 49244597884
assert manifest['strict_compile_flags'] == ['-j1', '-DElab.async=false', '-DwarningAsError=true']
assert manifest['compile_and_kernel_timeout_seconds'] == 1200
assert set(manifest['allowed_standard_axioms']) == {'propext', 'Classical.choice', 'Quot.sound'}
assert manifest['full_H3_proof'] is False and manifest['stock_verdict'] is None
assert manifest['concrete_row_closures_supplied'] == 0
for field in ['upstream_commit', 'formal_commit', 'mathlib_commit', 'lean_commit', 'lean_archive_sha256', 'upstream_inputs', 'required_type']:
    assert manifest[field] == json.loads((ACTUAL / 'gate-manifest.json').read_bytes())[field]

workflow = yaml.load(workflow_b, Loader=yaml.BaseLoader)
assert set(workflow['on']) == {'push'}
assert workflow['on']['push']['branches'] == [manifest['branch']]
expected_paths = {manifest['workflow_path'], manifest['package_path'] + '/gate-manifest.json'}
expected_paths.update(manifest['package_path'] + '/' + name for name in manifest['package_files'])
assert set(workflow['on']['push']['paths']) == expected_paths
assert workflow['permissions'] == {'contents': 'read'}
assert workflow['concurrency'] == {'group': 'e1052-region-bridge-b3e8', 'cancel-in-progress': 'false'}
assert set(workflow['jobs']) == {'regional-bridge'}
job = workflow['jobs']['regional-bridge']
assert job['timeout-minutes'] == '120' and job['runs-on'] == 'ubuntu-24.04'
checkouts = [s['with'] for s in job['steps'] if s.get('uses', '').startswith('actions/checkout@')]
assert len(checkouts) == 4
by_path = {s['path']: s for s in checkouts}
assert by_path['harness']['ref'] == '${{ github.sha }}'
assert by_path['verified-prefix']['ref'] == manifest['verified_prefix_commit']
assert by_path['upstream']['ref'] == manifest['upstream_commit']
assert by_path['formal']['ref'] == manifest['formal_commit']
assert all(c['persist-credentials'] == 'false' for c in checkouts)
assert all(s['uses'] == 'actions/checkout@11d5960a326750d5838078e36cf38b85af677262' for s in job['steps'] if s.get('uses', '').startswith('actions/checkout@'))
run_steps = [s for s in job['steps'] if 'run' in s]
assert [s['run'].rsplit(' ', 1)[1] for s in run_steps] == ['source', 'install', 'cache', 'prepare', 'build', 'check', 'collect']
for step in run_steps:
    assert step['run'].startswith('python3 -I -u harness/' + manifest['package_path'] + '/check.py ')
    if step['run'].endswith(' collect'):
        assert step['if'] == 'always()' and step['continue-on-error'] == 'true'
    else:
        assert 'continue-on-error' not in step
assert job['steps'][-1]['if'] == 'always()'
assert job['steps'][-1]['uses'] == 'actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02'

report = {
    'schema': 'e1052-regional-gate-independent-source-review-v1',
    'session_id': 'sess-20261214-0606-b3e8', 'reviewer': '/root/audit_prs',
    'status': 'SOURCE_AND_GUARD_GATE_REVIEW_PASSED_ACTUAL_EXECUTION_PENDING',
    'driver': meta(driver_b), 'manifest': meta(manifest_b), 'workflow': meta(workflow_b),
    'guard': meta(guard), 'bridge': meta(bridge), 'guard_builder': meta((PACKAGE / 'build_guard.py').read_bytes()),
    'accepted_control_driver': meta(base_b), 'unchanged_control_functions': unchanged,
    'both_compile_audit_kernel_loops_identical': True,
    'transport_body_identical_except_schema_and_marker_names': True,
    'only_transport_selection_change': 'Also include exact module and canonical Lean source texts; all relative paths and stream hashes retained.',
    'guard_independently_regenerated_from_exact_canonical_body': True,
    'pointwise_and_regional_quantifier_binders_reviewed': True,
    'five_bridge_and_six_guard_declarations_audited': True,
    'named_axiom_reports': 16, 'strict_compiles_required': 3, 'independent_kernel_replays_required': 3,
    'manual_event_review': ['repository/ref/event HEAD and every owned file Git blob pinned',
        'exact previously accepted immutable prefix copied unchanged',
        'canonical parent bound before independent expanded guard generation',
        'fresh module directory and fresh objects required',
        'strict one-thread synchronous warning checks and real1200-second process deadlines',
        'exact source-position named standard-axiom audits and native object preservation',
        'success written only after all six actual proof commands and all16 reports',
        'full artifacts always retained; bounded text export cannot substitute for proof acceptance'],
    'source_review': '7616cb8eca7ad494ba66b5b77fd9a3bc4ef08ca5',
    'actual_base_review': 'ac0a0210d914f3c2910014af0d1319c56a0b7810',
    'new_Lean_jobs': 0, 'ref_writes': 0, 'concrete_row_closures_supplied': 0,
    'full_H3_proof': False, 'stock_verdict': None,
}
(HERE / 'gate-review.json').write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
print(json.dumps({k: report[k] for k in ['status', 'driver', 'manifest', 'workflow', 'guard', 'named_axiom_reports', 'new_Lean_jobs']}, indent=2))
