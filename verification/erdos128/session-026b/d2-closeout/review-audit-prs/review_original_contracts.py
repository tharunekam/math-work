#!/usr/bin/env python3
"""Independently bind the original E128 D2 plan, literal endpoints and dimensions.

This is a source-only review. It imports no original or artifact Python module,
executes no Lean, and does not authenticate or download any proof artifact.
"""
from pathlib import Path
import datetime, hashlib, json, re

ROOT = Path('/workspace/scratch/448e01ac7b0a/e128-026b')
INPUT = ROOT / 'eligibility'
OUT = ROOT / 'review-audit-prs'
checks = []

def need(ok, label):
    checks.append({'label': label, 'passed': bool(ok)})
    if not ok:
        raise ValueError(label)

def binding(raw):
    return {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}

def literal(path):
    return path.read_bytes(), json.loads(path.read_bytes())

plan_raw, plan = literal(INPUT / 'plan-full-d2.json')
request_raw, request = literal(INPUT / 'assembly-request.json')
pins_raw, pins = literal(INPUT / 'pins.json')
contract = (INPUT / 'E128Expected46fb.lean').read_bytes()
need(binding(plan_raw) == {'bytes': 155601,
     'sha256': 'ba1646ba52be9932e228d96f3fbf904af268d1d9c1cb90b33037f8cb4a9d38d4',
     'git_blob': '4d1334cabcf5a0a03205007ad3201ff4691a59c1'}, 'exact immutable original plan')
need(binding(request_raw) == {k: plan['assembly']['request'][k] for k in ('bytes', 'sha256', 'git_blob')},
     'assembly request exact plan-bound Git bytes')
need(binding(contract) == {'bytes': 2539,
     'sha256': '9a3c149348948035b8b45e4872e83688bc7260e3f54c2e1ca882df76f6c07653',
     'git_blob': 'b0828a828041c0c08440c763d2a9080a3002a65f'}, 'exact original independent literal contract')
need(binding(contract) == {k: request['contract'][k] for k in ('bytes', 'sha256', 'git_blob')} and
     request['contract']['content'].encode() == contract, 'all five contract bytes embedded in original request')
need(plan['source_commit'] == 'f51b76cd5094565d00a3b5bfe40149cb6cbe7d4c' and
     plan['source_tree'] == 'f92fd0bb21e6f80529a1d83eb52ae81f64b833d5' and
     plan['source_base_commit'] == 'f1df7857205cbd7326bfcd2f5c56e11cb6ba00b4',
     'original immutable source cohort')
need(plan['scope'] == 'full_d2_core' and plan['seed_path'] == [] and plan['whole_domain_binding'] is True,
     'original whole D2 domain and empty seed retained')
need(plan['domain_binding'] == '6858a261082cba00d4f29b0a8c3205a3b5031bdc8e314681623e9c2b625df944',
     'original domain identity')
need(binding(pins_raw) == plan['pins'] and pins['toolchain'] == 'leanprover/lean4:v4.33.1' and
     pins['compiler_commit'] == '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' and
     pins['mathlib_commit'] == '0df444a360eaa60ab8c11dca51a86af692955474' and
     pins['allowed_axioms'] == ['propext', 'Classical.choice', 'Quot.sound'],
     'exact upstream toolchain, Mathlib and standard-only axiom allowlist')
need(len(plan['harness_files']) == 10 and len(plan['adapter_files']) == 11 and
     len({x['path'] for x in plan['harness_files'] + plan['adapter_files']}) == 21,
     'exact twenty-one original control files')
bundles = (INPUT / 'bundles.py').read_bytes()
bundles_binding = next(x for x in plan['adapter_files'] if x['path'].endswith('/bundles.py'))
need(binding(bundles) == {k: bundles_binding[k] for k in ('bytes', 'sha256', 'git_blob')},
     'original proof authenticator bytes unchanged')
need(plan['leaf_count'] == 1272 and plan['branch_count'] == 1271 and plan['group_count'] == 40,
     'original complete decomposition counts')
need([x['id'] for x in plan['shards']] == [f's{i:02d}' for i in range(24)] and
     all(len(x['leaf_ids']) == 53 for x in plan['shards']), 'twenty-four exact53-leaf shards')
leaf_ids = [x for shard in plan['shards'] for x in shard['leaf_ids']]
need(sorted(leaf_ids) == list(range(1272)), 'all1272 original leaves covered once')
common = plan['common_modules']
leaves = [f'E128Session46fb.D2FullLeaf{i:04d}' for i in range(1272)]
fresh = [f'E128Session46fb.D2FullGroup{i:04d}' for i in range(40)] + [
    'E128Session46fb.D2FullRoot', 'E128Session46fb.TwoRows', 'E128Session46fb.D2FullResult']
need(len(common) == 14 and plan['assembly']['imported_modules'] == sorted(common + leaves) and
     len(set(plan['assembly']['imported_modules'])) == 1286,
     'exact1286 original imported module union')
need(plan['assembly']['new_modules'] == fresh and
     [x['module'] for x in request['modules']] == common + leaves + fresh,
     'exact1329-module request including43 fresh original assembly modules')
need(len(request['data']) == 7 and len(request['theorems']) == 1304 and len(request['borrowed_theorems']) == 5,
     'original data and named theorem request counts')
names = ['literal_core_mask', 'exact_donor', 'exact_registered_donor', 'exact_rows', 'exact_transfer']
need(request['contract']['theorems'] == ['E128Expected46fb.' + name for name in names],
     'all five original literal contract names/order')
types = {match.group(1): match.group(2).strip() for match in re.finditer(
    r'(?m)^theorem ([A-Za-z0-9_]+)([\s\S]*?) := by\n', contract.decode())}
need(list(types) == names, 'all five literal statements independently separated from proof bodies')
donor = ' '.join(types['exact_donor'].split())
need(donor == ': ∀ w : Fin 14 → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 → '
     '(∀ a : Fin 14 → Bool, (∀ i j, a i = true → a j = true → '
     '¬ _root_.W9061604VegaDonors.donorRel true i j) → '
     '(∑ i, if a i then w i else 0) ≤ (2 / 5 : ℝ)) → '
     '((1 / 2 : ℝ) < ∑ j : Fin 14, if _root_.W9061604VegaDonors.selected (2 : Fin 4) j then w j else 0) ∧ '
     '(∀ j, _root_.W9061604VegaDonors.occupied (2 : Fin 4) j = false → w j = 0) → '
     '∃ t : Fin 14 → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ w i) ∧ (∑ i, t i) = (1 / 2 : ℝ) ∧ '
     '_root_.W160Interpolation.edge (_root_.W9061604VegaDonors.donorRel true) t t ≤ (1 / 25 : ℝ)',
     'independent full expanded arbitrary-weight donor type with only original assumptions')
need(' '.join(types['exact_rows'].split()) ==
     ': ∀ k : Fin 13, _root_.W9061604VegaDonors.rowDomain k = (2 : Fin 4) ↔ k = 1 ∨ k = 4',
     'original exact rows1/4 classification')
need(' '.join(types['exact_registered_donor'].split()) ==
     ': _root_.W9061604VegaDonors.SparseOn true (_root_.W9061604VegaDonors.ImageRegion (2 : Fin 4))',
     'original registered donor alias has no additional parameters')
need(' '.join(types['literal_core_mask'].split()) ==
     ': (∀ j : Fin 14, _root_.W9061604VegaDonors.selected (2 : Fin 4) j = decide (j.val < 8)) ∧ '
     '(∀ j : Fin 14, _root_.W9061604VegaDonors.occupied (2 : Fin 4) j = true)',
     'original selected first8 and fully occupied14 mask')
transfer = ' '.join(types['exact_transfer'].split())
need(transfer == '(k : Fin 13) (hk : k = 1 ∨ k = 4) (w : (Fin 8 ⊕ Fin 8) → ℝ) '
     '(hw : ∀ i, 0 ≤ w i) (hn : (∑ i, w i) = 1) '
     '(hind : ∀ I : Finset (Fin 8 ⊕ Fin 8), (∀ x ∈ I, ∀ y ∈ I, ¬ _root_.W160VegaRounding.adj x y) → '
     '(∑ x ∈ I, w x) < (2 / 5 : ℝ)) (hheavy : (1 / 2 : ℝ) < ∑ p : Fin 8, w (Sum.inl p)) '
     '(support : ∀ i, 0 < w i → _root_.W9061604VegaDonors.active k i = true) : '
     '∃ (I : Finset (Fin 8 ⊕ Fin 8)) (j : Fin 8 ⊕ Fin 8), j ∉ I ∧ (∑ i ∈ I, w i) ≤ (1 / 2 : ℝ) ∧ '
     '(1 / 2 : ℝ) - (∑ i ∈ I, w i) ≤ w j ∧ '
     '25 * _root_.W160VegaRounding.energy (_root_.W160VegaRounding.choose w I j) ≤ 1',
     'independent exact original row transfer type with no added certificate or symmetry assumptions')
packages = len(pins['packages'])
final_pairs = len(fresh) + 1
final_commands = 7 + 2 * (2 + 2 * packages) + len(request['modules']) + len(request['data']) + 2 * final_pairs + 1
final_named = len(request['borrowed_theorems']) + len(request['theorems']) + len(names)
need(packages == 9 and final_pairs == 44 and final_commands == 1472 and final_named == 1314,
     'original final44 strict/kernel pairs,1472 commands and1314 named reports independently recomputed')
need(24 * (14 + 53 + 1) + final_pairs == 1676 and
     24 * (5 + len(plan['common_theorems']) + 53 * 7) + final_named == 11010,
     'complete original24-shard plus final coverage1676pairs and11010reports')
need(request['compile_timeout_seconds'] == 1200 and request['kernel_timeout_seconds'] == 900 and
     request['total_timeout_seconds'] == 14400, 'original strict resource limits retained')
report = {
    'schema': 'e128-d2-independent-original-plan-contract-review-v1',
    'session_id': 'sess-20261214-0607-026b', 'reviewer': '/root/audit_prs',
    'status': 'ORIGINAL_PLAN_AND_FIVE_LITERAL_CONTRACTS_SOURCE_REVIEW_PASS',
    'utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'checks_passed': len(checks), 'blocking_findings': [], 'checks': checks,
    'inputs': {name: binding((INPUT / name).read_bytes()) for name in
               ['plan-full-d2.json', 'assembly-request.json', 'pins.json', 'bundles.py', 'E128Expected46fb.lean']},
    'literal_types': types,
    'expected_counts': {'shards': 24, 'leaves': 1272, 'imported_modules': 1286,
                        'new_final_pairs': final_pairs, 'final_commands': final_commands,
                        'final_named_reports': final_named, 'all_pairs': 1676,
                        'all_named_reports': 11010, 'original_control_files': 21},
    'review_program': binding(Path(__file__).read_bytes()),
    'proof_or_reader_execution': False, 'artifact_downloaded': False, 'original_parser_imported': False,
    'proof_acceptance': False, 'full_Erdos128_proved': False, 'registered_H2_proved': False,
    'scope': 'Original full D2 donor and original rows1/4 only. This source review does not authenticate native receipts.',
}
destination = OUT / 'original-contract-and-plan-review.json'
with destination.open('x') as stream:
    json.dump(report, stream, indent=2)
    stream.write('\n')
print(json.dumps({'path': str(destination), **binding(destination.read_bytes()), 'checks_passed': len(checks)}))
