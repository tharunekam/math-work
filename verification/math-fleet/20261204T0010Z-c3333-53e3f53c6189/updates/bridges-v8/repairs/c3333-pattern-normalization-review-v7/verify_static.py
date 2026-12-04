#!/usr/bin/env python3
"""Verify the exact one-application repair and genuine failure binding; no Lean."""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent
SOURCE_SHA = 'cd45b005755ffb61a1978202db826100503360cd41fc8adb7ab871d017c13265'
PRIOR_SHA = 'f5e1470a6a6d976711a4e4c6bdbc4b8e2339e014962d3b3e428cf01c216f4055'
K_SHA = '06cb748fe4433cb9c0871dec3aec48736208343441117858a78ed6acdc6f11d7'
RAW_SHA = 'f61d356725eac4fe5c8e13bb2c07d259911f44b23e31702e719c582220705643'
INTEGRITY_SHA = 'cd4de52f03d4db099fdd726393c327b761b0866d5828f3b8e29e65d6bacff696'
groups = []


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(name, condition):
    if not condition:
        raise SystemExit('FAIL: ' + name)
    groups.append({'name': name, 'passed': True})


source_path = ROOT / 'PatternNormalization35Review.lean'
prior_path = ROOT / 'reference/PatternNormalization35Review.v6.lean'
source, prior = source_path.read_text(), prior_path.read_text()
require('exact_candidate_and_prior_pins', sha(source_path) == SOURCE_SHA and sha(prior_path) == PRIOR_SHA
        and len(source.encode()) == 38944 and len(prior.encode()) == 38927)
old_line = "      _ = (Array.ofFn f)[j.val]'hi := getElem!_pos _ _ hi\n"
new_line = "      _ = (Array.ofFn f)[j.val]'hi := getElem!_pos (Array.ofFn f) j.val hi\n"
require('only_one_application_changed', prior.count(old_line) == 1
        and source == prior.replace(old_line, new_line)
        and prior.splitlines()[833] == old_line.rstrip('\n'))
start = source.index('theorem transposeRaw_parity ')
body_start = source.index(':= by\n', start) + len(':= by\n')
body_end = source.index('\n#check transposeRaw_parity', body_start)
require('exact_body_and_explicit_collection_index', source[body_start:body_end] == (ROOT / 'PROOF_BODY.txt').read_text()
        and len(source[body_start:body_end].encode()) == 640
        and 'getElem!_pos (Array.ofFn f) j.val hi' in source[body_start:body_end])
names = lambda text: re.findall(r'^theorem\s+(\w+)', text, re.M)
reports = lambda text: re.findall(r'^#print axioms (\S+)', text, re.M)
inventory = json.loads((ROOT / 'theorem-inventory.json').read_text())
require('all26_names_reports_and_inventory_retained', names(source) == names(prior) == reports(source) == reports(prior)
        and len(names(source)) == 26
        and inventory['theorems'] == ['Packing35.PatternNormalizationReview.' + n for n in names(source)]
        and inventory['new_public_helpers'] == [])
require('imports_options_markers_and_proof_policy_preserved',
        re.findall(r'^(?:import|set_option|#check) .*$', source, re.M)
        == re.findall(r'^(?:import|set_option|#check) .*$', prior, re.M)
        and not re.search(r'\b(?:sorry|admit|native_decide|unsafe)\b|^axiom\s', source, re.M))
k_path = ROOT / 'reference/PatternPrefixKReview.lean'
raw_path = ROOT / 'reference/failed-k-receipt.json'
require('exact_failed_K_source_and_receipt', sha(k_path) == K_SHA and sha(raw_path) == RAW_SHA)
r = json.loads(raw_path.read_text())
m = next(x for x in r['compile_ledger']['modules'] if x['module'] == 'PatternPrefixKReview')
require('single_actual_error_maps_to_replaced_application', len(m['compiler_errors']) == 1
        and m['compiler_errors'][0]['pos'] == {'column': 38, 'line': 842}
        and m['compiler_errors'][0]['endPos'] == {'column': 57, 'line': 842}
        and 'GetElem? ℕ ℕ' in m['compiler_errors'][0]['data']
        and k_path.read_text().splitlines()[841] == old_line.rstrip('\n')
        and k_path.read_text().splitlines()[841][38:57] == 'getElem!_pos _ _ hi')
require('genuine_failed_diagnostic_scope', m['source_sha256'] == K_SHA
        and m['exit_code'] == 1 and m['stopped_for'] is None and m['timeout_seconds'] == 180
        and m['elapsed_seconds'] == 33.227800108
        and all(int(line.split()[1]) == 0 for key in ['cgroup_memory_events_before', 'cgroup_memory_events_after']
                for line in m[key].splitlines())
        and r['observed_axiom_report_count'] == 60 and r['module_count'] == 3 and r['theorem_count'] == 68
        and r['helper_check_passed'] is False and r['kernel_compile_success'] is False
        and not any(n.startswith('Packing35.PatternPrefixKReview.') for n in r['axioms']))
integrity_path = ROOT / 'reference/failed-k-artifact-integrity.json'
integrity = json.loads(integrity_path.read_text())
require('verified_artifact_record_bound_without_zip_copy', sha(integrity_path) == INTEGRITY_SHA
        and integrity['integrity_passed'] is True and integrity['raw_receipt_sha256'] == RAW_SHA
        and integrity['run_id'] == 47293756565 and integrity['commit'] == r['evidence_commit']
        and integrity['hosted_helper_check_passed'] is False and integrity['axiom_report_count'] == 60
        and not any(p.suffix.lower() == '.zip' for p in ROOT.rglob('*') if p.is_file()))
api = ROOT / 'reference/Array-explicit-bang-call.txt'
require('cached_explicit_argument_shape_pinned', sha(api) == '1244f84bcd13f188d1f96d5d12758686a074e92d4dace47bceec2b214dd6933c'
        and 'getElem!_pos xs i h' in api.read_text())
review = json.loads((ROOT / 'SOURCE_REVIEW.json').read_text())
require('independent_minimal_source_review_present',
        all(value in json.dumps(review) for value in [SOURCE_SHA, PRIOR_SHA, RAW_SHA]))
prov = json.loads((ROOT / 'source-provenance.json').read_text())
require('uncompiled_scope_and_unchanged_L8_gate', prov['source']['sha256'] == SOURCE_SHA
        and all(value is False for value in prov['scope'].values())
        and prov['next_gate']['module'] == 'PatternPrefixLReview'
        and prov['next_gate']['prefix_reports'] == 8 and prov['next_gate']['total_reports'] == 68
        and prov['next_gate']['prefix_timeout_seconds'] == 180
        and prov['next_gate']['full_retry_before_prefix_success'] is False)
result = {'kind': 'focused_actual_API_error_source_preservation_review', 'passed': True,
          'source_sha256': SOURCE_SHA, 'groups': groups, 'group_count': len(groups),
          'lean_executed': False, 'kernel_checked': False, 'resource_improvement_established': False,
          'official_checked': False, 'full_root_accepted': False}
(ROOT / 'STATIC_REVIEW.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({'passed': True, 'groups': len(groups), 'source_sha256': SOURCE_SHA, 'kernel_checked': False}))
