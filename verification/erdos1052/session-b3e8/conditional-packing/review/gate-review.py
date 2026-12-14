#!/usr/bin/env python3
"""Read-only source review of the separately verified integrated-prefix gate."""
import ast
import hashlib
import json
import re
from pathlib import Path
import yaml

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / 'prefix-actual-review-b3e8/base/text'

def meta(b):
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()}

driver_b, manifest_b, workflow_b = ((HERE / p).read_bytes() for p in ['check.py', 'gate-manifest.json', 'workflow.yml'])
assert meta(driver_b)['git_blob'] == 'f67a93e2e88ee67f0c745b3298909e60f694b14d'
assert meta(manifest_b)['git_blob'] == '64a4e3a7821a689bf47bff82978284a6ff168b5f'
assert meta(workflow_b)['git_blob'] == '5b09049c7e048a16854828c71dc77ebfc348a987'
manifest = json.loads(manifest_b)
source_manifest = json.loads((HERE / 'manifest.json').read_bytes())
base_b = (BASE / 'check.py').read_bytes()
assert meta(base_b)['git_blob'] == '534a46e45bcab40a9ec9b314ae993fbe7c36b696'
driver, base = driver_b.decode(), base_b.decode()
tree, base_tree = ast.parse(driver), ast.parse(base)
functions = {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}
base_functions = {n.name: n for n in base_tree.body if isinstance(n, ast.FunctionDef)}
assert set(functions) == set(base_functions)
identical = sorted(k for k in functions if ast.dump(functions[k]) == ast.dump(base_functions[k]))
assert len(identical) == 17
assert set(functions) - set(identical) == {'source', 'check', 'install', 'collect'}
for name in identical:
    assert ast.get_source_segment(driver, functions[name]) == ast.get_source_segment(base, base_functions[name])
install = ast.get_source_segment(driver, functions['install'])
assert install.replace('lean-conditional-packing-b3e8.tar.zst', 'lean-conditional-suffix-b3e8.tar.zst') == ast.get_source_segment(base, base_functions['install'])
collect = ast.get_source_segment(driver, functions['collect'])
assert collect.replace('PrunedPackingContractB3e8.lean', 'ConditionalSuffixContractB3e8.lean').replace('e1052-conditional-packing', 'e1052-conditional-suffix').replace('H3_CONDITIONAL_PACKING', 'H3_CONDITIONAL_SUFFIX') == ast.get_source_segment(base, base_functions['collect'])
old_check = ast.get_source_segment(base, base_functions['check']).split('    write_json("status.json", {', 1)[0]
new_check = ast.get_source_segment(driver, functions['check']).split('    write_json("status.json", {', 1)[0]
assert old_check == new_check
for name, binding in manifest['package_files'].items():
    assert meta((HERE / name).read_bytes()) == binding, name
assert meta(workflow_b)['sha256'] == manifest['workflow_sha256']
assert manifest['generation_inputs'] == source_manifest['inputs']
assert manifest['compile_order'] == ['H3PrunedPackingB3e8', 'PrunedPackingContractB3e8']
assert manifest['source_budget'] == {
    'original_prefix_bytes': 497795, 'verified_factored_prefix_bytes': 485623,
    'verified_pruned_prefix_bytes': 465215, 'integrated_prefix_bytes': 458717,
    'source_limit_bytes': 524288, 'headroom_bytes': 65571,
    'saved_from_verified_pruned_bytes': 6498, 'saved_from_original_bytes': 39078,
    'accounting': 'Exact UTF-8 bytes of the entire generated Lean module, including the representation helpers and preserved attribution.',
}
assert manifest['all_three_original_source_inverses_required'] is True
assert manifest['full_H3_proof'] is False and manifest['stock_verdict'] is None
assert manifest['concrete_row_closures_supplied'] == 0
base_manifest = json.loads((BASE / 'gate-manifest.json').read_bytes())
for field in ['upstream_commit', 'formal_commit', 'mathlib_commit', 'lean_commit', 'lean_archive_sha256',
              'upstream_inputs', 'required_module', 'required_type', 'strict_compile_flags',
              'compile_and_kernel_timeout_seconds', 'mathlib_memory_policy']:
    assert manifest[field] == base_manifest[field], field

# Evaluate only the inherited pure literal constructor against the immutable
# original. It must agree with the separate builder and the frozen source bytes.
constants = {'TABLES', 'COUNTS', 'CONTRACT_NAMESPACE', 'CONTRACT_HEADER'}
selected = [n for n in tree.body if
    (isinstance(n, ast.Assign) and any(isinstance(t, ast.Name) and t.id in constants for t in n.targets)) or
    (isinstance(n, ast.FunctionDef) and n.name in {'need', 'literal_contract'})]
env = {'hashlib': hashlib, 're': re}
exec(compile(ast.Module(body=selected, type_ignores=[]), '<inherited pure literal constructor>', 'exec'), env)
literal, tables, reports = env['literal_contract']((BASE / 'inherited-H3Prefix0366.lean').read_bytes())
assert literal == (HERE / 'PrunedPackingContractB3e8.lean').read_bytes()
assert len(tables) == 24 and sum(t['length'] for t in tables) == 922
assert reports == manifest['required_axiom_reports']['PrunedPackingContractB3e8']
assert len(reports) == 27
assert manifest['required_axiom_reports']['H3PrunedPackingB3e8'] == base_manifest['required_axiom_reports']['H3ConditionalSuffixB3e8']
assert sum(map(len, manifest['required_axiom_reports'].values())) == 32

workflow = yaml.load(workflow_b, Loader=yaml.BaseLoader)
assert set(workflow['on']) == {'push'} and workflow['on']['push']['branches'] == [manifest['branch']]
expected_paths = {manifest['workflow_path'], manifest['package_path'] + '/gate-manifest.json'}
expected_paths.update(manifest['package_path'] + '/' + name for name in manifest['package_files'])
assert set(workflow['on']['push']['paths']) == expected_paths and len(expected_paths) == 9
assert workflow['permissions'] == {'contents': 'read'}
assert workflow['concurrency'] == {'group': 'e1052-conditional-packing-b3e8', 'cancel-in-progress': 'false'}
assert set(workflow['jobs']) == {'conditional-prefix'}
job = workflow['jobs']['conditional-prefix']
assert job['if'] == "github.repository == 'tharunekam/math-work'"
assert job['runs-on'] == 'ubuntu-24.04' and job['timeout-minutes'] == '120'
checkout_steps = [s for s in job['steps'] if s.get('uses', '').startswith('actions/checkout@')]
assert len(checkout_steps) == 6
assert all(s['uses'] == 'actions/checkout@11d5960a326750d5838078e36cf38b85af677262' for s in checkout_steps)
checkouts = {s['with']['path']: s['with'] for s in checkout_steps}
assert checkouts['harness']['ref'] == '${{ github.sha }}'
for path, field in [('original', 'prefix_commit'), ('numeric', 'numeric_commit'), ('baseline', 'baseline_commit'),
                    ('upstream', 'upstream_commit'), ('formal', 'formal_commit')]:
    assert checkouts[path]['ref'] == manifest[field]
assert all(c['persist-credentials'] == 'false' for c in checkouts.values())
assert manifest['prefix_commit'] == '9065dd28374e9b0cb7c9455c510a7a0b0852a76c'
assert manifest['numeric_commit'] == '50ba659a9ca6530793c36d2f5a193553a975d32c'
assert manifest['baseline_commit'] == 'ab2c89cdaefefead0c0eb674a718757d1d0bbbfa'
assert set(checkouts['baseline']['sparse-checkout'].splitlines()) == {'/' + p for p in manifest['baseline_paths'].values()}
assert set(checkouts['numeric']['sparse-checkout'].splitlines()) == {
    '/' + manifest['numeric_path'] + '/' + name for name in ['PureNumericDefault.lean', 'NumericPackingB3e8.lean', 'NumericPackingTablesB3e8.lean']}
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
    'schema': 'e1052-integrated-packing-gate-independent-review-v1',
    'session_id': 'sess-20261214-0606-b3e8', 'reviewer': '/root/audit_prs',
    'status': 'SOURCE_AND_ACTUAL_GATE_CONTROLS_REVIEWED_INTEGRATED_EXECUTION_PENDING',
    'driver': meta(driver_b), 'manifest': meta(manifest_b), 'workflow': meta(workflow_b),
    'accepted_control_driver': meta(base_b), 'byte_identical_control_functions': identical,
    'variant_renames_only_functions': ['install', 'collect'],
    'control_functions_identical_after_exact_variant_renames': 19,
    'entire_check_before_final_status_byte_identical': True,
    'seven_generation_inputs_pinned': True, 'all_three_exact_inverses_gated': True,
    'complete_source_budget_checks': manifest['source_budget'],
    'both_literal_builders_agree_with_exact_frozen_contract': True,
    'all_original_24_tables_and_922_values_bound': True,
    'strict_compiles_required': 2, 'independent_kernel_replays_required': 2,
    'exact_named_allowed_axiom_reports_required': 32,
    'manual_source_stage_review': ['event repository/ref/HEAD and every owned input Git blob bound',
        'all seven generation inputs pinned at exact immutable original/baseline/numeric commits',
        'fresh generated and module directories; exact source and inverse manifest regenerated',
        'all remaining original mathematical bytes and global options/imports/credits preserved',
        '25 owned old helpers superseded only by two verified pure Nat definitions; no retired references',
        'independent literal builder and inherited constructor must agree byte for byte',
        'unchanged canonical bootstrap, no-M Mathlib policy, process deadlines and independent kernel replay',
        'full raw artifacts and exact stream hashes retained; bounded transport cannot confer acceptance'],
    'source_review': '71ce150f693b4619139d8218126ffe5bd44de8d4',
    'actual_numeric_review': 'ef08684834477437b255a1a68b6ac622cca1320d',
    'new_Lean_jobs': 0, 'ref_writes': 0, 'concrete_row_closures_supplied': 0,
    'full_H3_proof': False, 'stock_verdict': None,
}
(HERE / 'gate-review.json').write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
print(json.dumps({k: report[k] for k in ['status', 'driver', 'manifest', 'workflow', 'control_functions_identical_after_exact_variant_renames', 'new_Lean_jobs']}, indent=2))
