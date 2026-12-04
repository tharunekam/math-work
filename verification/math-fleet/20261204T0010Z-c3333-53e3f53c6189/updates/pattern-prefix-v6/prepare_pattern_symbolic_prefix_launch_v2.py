#!/usr/bin/env python3
"""Freeze the exact L8 API repair and archive its uncompiled full V7 candidate.

This is a local preparation program. It performs no Git or network operation.
The operator must separately verify the remote parent and absence of every
nonworkflow path before uploading the resulting text-only transport.
"""
import argparse
import ast
import json
import re
from datetime import datetime, timezone
from pathlib import PurePosixPath

from prepare_bridge_update import ROOT, PREFIX, frozen, meta, encoded


PACKET = 'hosted-lean-pattern-symbolic-prefix-v2'
PACKET_MANIFEST = '500a38b46d69eabc4aa0db252962413efe9a285d7d41004af856fca7db6372c9'
SOURCE = 'c3333-pattern-prefix-diagnostic-v6'
SOURCE_MANIFEST = '22a7576cdf55a3ce35ceaf3d9505f023f7c32481e81a2d9fda4fb85765817038'
CANDIDATE = 'c3333-pattern-normalization-review-v7'
CANDIDATE_MANIFEST = 'd4847267b30d2fef4ab8bb242412ed5f96fbe01853d763109d583ba908a85836'
L_SHA = '90ecb931f9cd6480a7ef9ac4ff39755adb7b91ba2ad5171659929d87aa7bbe70'
CANDIDATE_SHA = 'cd45b005755ffb61a1978202db826100503360cd41fc8adb7ab871d017c13265'
CONSTRUCTION_SHA = '853e418e622aa809691daef1b874528c245db6511ba6d3f98b6bea35aa9b45b3'
REQUEST_SHA = '7bf4e7c6bf19cb769072585c1ba1c79c5130b65871df820a3f10e0cd38eecbe7'
DRIVER_SHA = '002d74ccf8bb75543fa7c1692396b2cbb3c6948549be7436b15e1463e3d0dea4'
WORKFLOW_SHA = '5f28037d348b4b4391b748ba611168f6f4a19cf52a2a6d0453cdc2ba41e21baf'
WORKFLOW = '.github/workflows/c3333-pattern-prefix.yml'
UPDATE = PREFIX + '/updates/pattern-prefix-v6'
BUILDER = 'prepare_pattern_symbolic_prefix_launch_v2.py'
CLOSING = 'PATTERN-SYMBOLIC-PREFIX-V2-CLOSING-REVIEW.json'
PRIOR_RUN = 47287306446
PRIOR_HEAD = '0dea63e172ab4f85897b0bc35847ee1f88653099'
PRIOR_RAW_SHA = '47f4d4cd560abe5093336643efcc11e2ca117d435776e2f3f70a649cdc24d58c'
PRIOR_INTEGRITY_SHA = '4120b31ce4678f62cbee32dda7bcb9bc5e81b33b7093c42a718ac49f6d62dd9f'
PRIOR_REQUEST_SHA = 'c93191fef8350418c16621c751246d4973a9690934f9ee732ef12960601e82d6'
FAILED_K_RUN = 47293756565
FAILED_K_HEAD = '53c51c86e3cf6b346d09964cd205bb10044e0074'
FAILED_K_SHA = '06cb748fe4433cb9c0871dec3aec48736208343441117858a78ed6acdc6f11d7'
FAILED_K_RAW_SHA = 'f61d356725eac4fe5c8e13bb2c07d259911f44b23e31702e719c582220705643'
FAILED_K_INTEGRITY_SHA = 'cd4de52f03d4db099fdd726393c327b761b0866d5828f3b8e29e65d6bacff696'
FAILED_K_REQUEST_SHA = '7c4bf0d567112ad7d7970dd06a22545ae732f5b2b12d03044efe19c87ab7ff98'
MODULE_NAMES = ['Geometry35', 'PhysicalSymmetry35Review', 'PatternPrefixLReview']
MODULE_COUNTS = [23, 37, 8]
L_NAMES = [
    'catalogRows_size', 'transposeRows_size', 'catalogIndex_bounded',
    'transposeRows_parity', 'transposeRaw_parity', 'transposeRaw_bounded',
    'transposeIndex_involutive', 'transposeIndex_no_fixed',
]
RESOURCE_POLICY = {
    'module_seconds': {'Geometry35': 480, 'PhysicalSymmetry35Review': 300,
                       'PatternPrefixLReview': 180},
    'compile_seconds': 1500, 'source_seconds': 1320, 'audit_reserve_seconds': 180,
    'memory': '6g', 'cpus': 2, 'limits_increased': False,
}
REQUIRED_FILES = {
    'prepare_completed_results.py': '5a51ca393ca838d823d7385d8864cb1cebd4ec81aa661a5c1134d4210d609f6b',
    'prepare_bridge_update.py': '45e44d5a7d30c023a8e4cc5dec6b5f7c4683889ca06ca2ffdb22b6e1c67475be',
    'PATTERN-V7-EXPLICIT-LOOKUP-SOURCE-REVIEW.json': '51ccf57192db8424a59104d7082ec8d44e796e918ea93e08f440c79761cb292a',
    'PATTERN-PREFIX-L-SOURCE-REVIEW.json': '41ec6e79bee2080a6774581c6ce991954349aa015c8768d0e8d144d06037e6d3',
    'BRIDGE-V7-RESULT-ANALYSIS.json': '8145409a59972495a5e7c82bbada678959117e1eff7f66511a4bdd24076cebe9',
    'bridge-v7-result-readback.json': '65f4c9ce400a78ee824c534704d23e963f864ccf0a120e7051443517cbd00e89',
    'PATTERN-SYMBOLIC-PREFIX-V1-RESULT-ANALYSIS.json': '713345621989857e94c873898a449ffc6429e0917e507792332d3667386be056',
    'pattern-symbolic-prefix-v1-result-readback.json': '92d396b200b54de30d379595409d3fe5f02a3dc151050dc860418618b6f7b4ec',
    'pr119-merge-readback.json': 'a67d785cb5d3b217681d7c5382a73d4086b2068d2e126c9501da8f231691cc54',
    'pr119-checkpoint-readback.json': '02be065618dc7f222b7c0a4c58038209bdf2e9e535f4a6d60751a5120d81317b',
}


def required(name, expected=None):
    """Read a genuine existing input; missing inputs block all output creation."""
    path = ROOT / name
    assert path.is_file() and not path.is_symlink(), 'Missing required regular input: ' + name
    data = path.read_bytes()
    if expected is not None:
        assert meta(data)['sha256'] == expected, 'Changed required input: ' + name
    return data


def literal_assignment(tree, name):
    matches = [node for node in tree.body if isinstance(node, ast.Assign)
               and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name)
               and node.targets[0].id == name]
    assert len(matches) == 1, 'Missing or repeated driver constant: ' + name
    return ast.literal_eval(matches[0].value)


def memory_events(raw):
    result = {}
    for line in raw.splitlines():
        key, value = line.split()
        assert key not in result
        result[key] = int(value)
    assert {'max', 'oom', 'oom_kill'} <= set(result)
    return result


def main():
    if not __debug__:
        raise RuntimeError('Run this frozen-input builder without Python optimization.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--parent', required=True)
    parser.add_argument('--packet-manifest-sha256', required=True)
    args = parser.parse_args()
    assert re.fullmatch(r'[0-9a-f]{40}', args.parent)
    assert args.packet_manifest_sha256 == PACKET_MANIFEST
    out, transport = ROOT / 'pattern-prefix-launch-v6', ROOT / 'pattern-prefix-transport-v6'
    assert not out.exists() and not out.is_symlink(), 'Refusing to overwrite a frozen launch'
    assert not transport.exists() and not transport.is_symlink(), 'Refusing to overwrite a frozen transport'

    # Read every required checkpoint/review before creating either output directory.
    extras = {name: required(name, expected) for name, expected in REQUIRED_FILES.items()}
    extras[BUILDER] = required(BUILDER)
    extras[CLOSING] = required(CLOSING)
    closing = json.loads(extras[CLOSING])
    assert closing['closing_review_passed'] is True
    assert closing['packet_manifest_sha256'] == PACKET_MANIFEST
    assert closing['launch_builder']['path'] == BUILDER
    assert closing['launch_builder']['source_review_passed'] is True
    assert closing['launch_builder']['sha256'] == meta(extras[BUILDER])['sha256']

    files = frozen(PACKET, args.packet_manifest_sha256)
    source_files = frozen(SOURCE, SOURCE_MANIFEST)
    candidate_files = frozen(CANDIDATE, CANDIDATE_MANIFEST)
    assert meta(files['helper-request.json'])['sha256'] == REQUEST_SHA
    assert meta(files['run_hosted.py'])['sha256'] == DRIVER_SHA
    assert meta(files['replay.yml'])['sha256'] == WORKFLOW_SHA
    request = json.loads(files['helper-request.json'])
    modules = request['modules']
    assert request['packet_kind'] == 'hosted_pattern_symbolic_prefix' and request['packet_revision'] == 2
    assert [module['name'] for module in modules] == MODULE_NAMES
    assert [len(module['declarations']) for module in modules] == MODULE_COUNTS
    reports = [name for module in modules for name in module['declarations']]
    assert len(reports) == len(set(reports)) == request['total_theorem_count'] == 68
    assert request['dependency_theorem_count'] == 60 and request['new_theorem_count'] == 8
    assert modules[-1]['declarations'] == ['Packing35.PatternPrefixLReview.' + name for name in L_NAMES]
    assert request['research_helpers_only'] is True and request['diagnostic_only'] is True
    assert request['diagnostic_continuation'] is True
    for key in ('full_pattern_module_checked', 'new_modules_kernel_checked', 'hosted_job_started',
                'official_checked', 'full_root_accepted', 'publication_ready'):
        assert request[key] is False
    assert request['full_pattern_reports_still_required'] == 26
    assert request['full_bridge_reports_still_required'] == 191
    assert request['new_mathematical_credit'] == 0
    assert request['resource_policy'] == RESOURCE_POLICY
    assert sorted(name for name in files if name.startswith('derived/') and name.endswith('.lean')) == sorted(
        module['source'] for module in modules)

    # Read constants without executing the driver; preserve the reviewed runtime and caps.
    driver_tree = ast.parse(files['run_hosted.py'].decode('utf-8'))
    assert literal_assignment(driver_tree, 'MODULE_SECONDS') == RESOURCE_POLICY['module_seconds']
    assert literal_assignment(driver_tree, 'COMPILE_SECONDS') == 1500
    assert literal_assignment(driver_tree, 'AUDIT_SECONDS') == 180
    assert literal_assignment(driver_tree, 'THEOREM_COUNT') == 68
    assert literal_assignment(driver_tree, 'NEW_THEOREM_COUNT') == 8
    assert literal_assignment(driver_tree, 'DEPENDENCY_THEOREM_COUNT') == 60
    assert literal_assignment(driver_tree, 'ORIGINAL_MODULES') == ['Geometry35']
    assert literal_assignment(driver_tree, 'ALLOWED_AXIOMS') == {'propext', 'Classical.choice', 'Quot.sound'}
    assert literal_assignment(driver_tree, 'MODULE_HASHES') == {m['name']: m['sha256'] for m in modules}
    shell = files['run_hosted.sh'].decode('utf-8')
    assert '--memory 6g --cpus 2' in shell and '--network none' in shell

    prior_path = f'bridge-observations/{PRIOR_RUN}/recovered/research-helper-receipt.json'
    integrity_path = f'bridge-observations/{PRIOR_RUN}/artifact-integrity.json'
    prior_raw = required(prior_path, PRIOR_RAW_SHA)
    integrity_raw = required(integrity_path, PRIOR_INTEGRITY_SHA)
    assert files['reference/failed-full-v7-helper-receipt.json'] == prior_raw
    assert files['reference/failed-full-v7-artifact-integrity.json'] == integrity_raw
    prior, integrity = json.loads(prior_raw), json.loads(integrity_raw)
    assert prior['evidence_commit'] == integrity['commit'] == PRIOR_HEAD
    assert prior['request_sha256'] == PRIOR_REQUEST_SHA
    assert prior['module_count'] == 12 and prior['theorem_count'] == 191
    assert prior['helper_check_passed'] is False and prior['kernel_compile_success'] is False
    assert prior['observed_axiom_report_count'] == 165
    assert integrity['run_id'] == PRIOR_RUN and integrity['integrity_passed'] is True
    assert integrity['raw_receipt_sha256'] == PRIOR_RAW_SHA and integrity['raw_receipt_bytes'] == 58062
    assert integrity['hosted_helper_check_passed'] is False
    assert integrity['audit_scope'] == 'successful_modules_only' and integrity['axiom_report_count'] == 165
    assert integrity['failed_modules'] == ['PatternNormalization35Review'] and not integrity['skipped_modules']
    assert integrity['artifact_id'] == 15819538694 and integrity['zip_bytes'] == 2539202
    assert integrity['zip_sha256'] == '9e9a2d373e3da530a041267be6715bfe4bcb06748274aa54d9835d3b5cd92463'
    for key in ('official_checked', 'full_root_accepted', 'publication_ready'):
        assert prior[key] is False and integrity[key] is False
    ledger = {row['module']: row for row in prior['compile_ledger']['modules']}
    assert len(ledger) == 12 and sum(row['kernel_compile_success'] is True for row in ledger.values()) == 11
    failed = ledger['PatternNormalization35Review']
    assert failed['source_sha256'] == '8e5d585dce3f77e009c2a351971c7aabe7458b30d4a4a513547603f92ff390f8'
    assert failed['kernel_compile_success'] is False and failed['exit_code'] == -15
    assert failed['stopped_for'] == 'module_timeout' and failed['timeout_seconds'] == 900
    assert failed['elapsed_seconds'] == 900.351152729
    error = failed['compiler_errors'][0]
    assert error['pos'] == {'column': 0, 'line': 823}
    assert error['endPos'] == {'column': 27, 'line': 836}
    assert error['kind'] == 'runtime.maxHeartbeats'
    assert 'timeout at `whnf`' in error['data'] and '20000000' in error['data']
    assert all(value == 0 for value in memory_events(failed['cgroup_memory_events_before']).values())
    assert all(value == 0 for value in memory_events(failed['cgroup_memory_events_after']).values())

    old_request_raw = required('hosted-lean-bridges-v7/helper-request.json', PRIOR_REQUEST_SHA)
    assert files['reference/full-v7-helper-request.json'] == old_request_raw
    old_request = json.loads(old_request_raw)
    old_modules = {m['name']: m for m in old_request['modules']}
    assert request['pins'] == old_request['pins']
    for module in modules[:2]:
        name = module['name']
        old, row = old_modules[name], ledger[name]
        data = files[module['source']]
        assert row['kernel_compile_success'] is True and row['exit_code'] == 0
        assert data == required('hosted-lean-bridges-v7/' + old['source'])
        assert meta(data)['sha256'] == module['sha256'] == old['sha256'] == row['source_sha256']
        assert len(data) == module['bytes'] == old['bytes']
        assert module['declarations'] == old['declarations']
        for declaration in module['declarations']:
            assert declaration in prior['axioms']
            assert set(prior['axioms'][declaration]) <= {'propext', 'Classical.choice', 'Quot.sound'}

    # The new repair responds only to the genuine failed K API application.
    k_raw = required(f'bridge-observations/{FAILED_K_RUN}/recovered/research-helper-receipt.json', FAILED_K_RAW_SHA)
    k_integrity_raw = required(f'bridge-observations/{FAILED_K_RUN}/artifact-integrity.json', FAILED_K_INTEGRITY_SHA)
    assert files['reference/failed-symbolic-prefix-v1-helper-receipt.json'] == k_raw
    assert files['reference/failed-symbolic-prefix-v1-artifact-integrity.json'] == k_integrity_raw
    assert source_files['reference/failed-k-receipt.json'] == candidate_files['reference/failed-k-receipt.json'] == k_raw
    assert source_files['reference/failed-k-artifact-integrity.json'] == candidate_files['reference/failed-k-artifact-integrity.json'] == k_integrity_raw
    k_receipt, k_integrity = json.loads(k_raw), json.loads(k_integrity_raw)
    assert k_receipt['evidence_commit'] == k_integrity['commit'] == FAILED_K_HEAD
    assert k_receipt['request_sha256'] == FAILED_K_REQUEST_SHA
    assert k_receipt['module_count'] == 3 and k_receipt['theorem_count'] == 68
    assert k_receipt['observed_axiom_report_count'] == 60
    assert k_receipt['helper_check_passed'] is False and k_receipt['kernel_compile_success'] is False
    assert k_integrity['run_id'] == FAILED_K_RUN and k_integrity['integrity_passed'] is True
    assert k_integrity['raw_receipt_sha256'] == FAILED_K_RAW_SHA and k_integrity['raw_receipt_bytes'] == 22322
    assert k_integrity['hosted_helper_check_passed'] is False and k_integrity['axiom_report_count'] == 60
    assert k_integrity['failed_modules'] == ['PatternPrefixKReview'] and not k_integrity['skipped_modules']
    assert k_integrity['audit_scope'] == 'successful_modules_only'
    assert k_integrity['artifact_id'] == 15821940986 and k_integrity['zip_bytes'] == 690508
    assert k_integrity['zip_sha256'] == '9104de7de2c337d926b02f9abacb956fbcd19754b83f5da86806cea94a46faf4'
    k_ledger = {row['module']: row for row in k_receipt['compile_ledger']['modules']}
    assert list(k_ledger) == ['Geometry35', 'PhysicalSymmetry35Review', 'PatternPrefixKReview']
    for name in MODULE_NAMES[:2]:
        assert k_ledger[name]['kernel_compile_success'] is True
        assert k_ledger[name]['source_sha256'] == ledger[name]['source_sha256']
    k_failed = k_ledger['PatternPrefixKReview']
    assert k_failed['source_sha256'] == FAILED_K_SHA
    assert k_failed['exit_code'] == 1 and k_failed['stopped_for'] is None and k_failed['timeout_seconds'] == 180
    assert k_failed['elapsed_seconds'] == 33.227800108 and len(k_failed['compiler_errors']) == 1
    k_error = k_failed['compiler_errors'][0]
    assert k_error['pos'] == {'column': 38, 'line': 842}
    assert k_error['endPos'] == {'column': 57, 'line': 842}
    assert k_error['kind'] == 'lean.synthInstanceFailed._namedError' and 'GetElem? ℕ ℕ' in k_error['data']
    assert all(value == 0 for key in ('cgroup_memory_events_before', 'cgroup_memory_events_after')
               for value in memory_events(k_failed[key]).values())
    assert not any(name.startswith('Packing35.PatternPrefixKReview.') for name in k_receipt['axioms'])
    for record in (k_receipt, k_integrity):
        for key in ('official_checked', 'full_root_accepted', 'publication_ready'):
            assert record[key] is False

    l_source = source_files['PatternPrefixLReview.lean']
    full_source = candidate_files['PatternNormalization35Review.lean']
    assert files[modules[-1]['source']] == l_source
    assert meta(l_source)['sha256'] == modules[-1]['sha256'] == L_SHA
    assert len(l_source) == modules[-1]['bytes'] == 25357
    assert meta(full_source)['sha256'] == CANDIDATE_SHA and len(full_source) == 38944
    old_full = candidate_files['reference/PatternNormalization35Review.v6.lean']
    assert meta(old_full)['sha256'] == 'f5e1470a6a6d976711a4e4c6bdbc4b8e2339e014962d3b3e428cf01c216f4055'
    old_call = b'getElem!_pos _ _ hi'
    new_call = b'getElem!_pos (Array.ofFn f) j.val hi'
    assert old_full.count(old_call) == 1 and full_source == old_full.replace(old_call, new_call)
    assert len(full_source) - len(old_full) == 17
    old_k = source_files['reference/PatternPrefixKReview.lean']
    assert meta(old_k)['sha256'] == FAILED_K_SHA
    assert old_k.decode('utf-8').splitlines()[841][38:57] == old_call.decode('utf-8')
    assert l_source == old_k.replace(b'Packing35.PatternPrefixKReview', b'Packing35.PatternPrefixLReview').replace(
        b'Pattern V6', b'Pattern V7').replace(old_call, new_call)
    assert files['reference/PatternNormalization35Review.v7.lean'] == full_source
    assert source_files['reference/PatternNormalization35Review.v7.lean'] == full_source
    assert source_files['reference/full-v7-MANIFEST.json'] == candidate_files['MANIFEST.json']
    full_inventory = json.loads(candidate_files['theorem-inventory.json'])
    assert full_inventory['theorems'] == old_modules['PatternNormalization35Review']['declarations']
    assert full_inventory['theorem_count'] == full_inventory['axiom_report_count'] == 26
    construction_raw = source_files['prefix-construction.json']
    assert meta(construction_raw)['sha256'] == request['prefix_construction_sha256'] == CONSTRUCTION_SHA
    construction = json.loads(construction_raw)
    assert len(construction['prefixes']) == 1
    cut = construction['prefixes'][0]
    assert cut['cut_end_byte_exclusive'] == 24661 and cut['cut_through_line'] == 875
    retained = full_source[:cut['cut_end_byte_exclusive']].decode('utf-8')
    assert retained.endswith('#check transposeIndex_no_fixed\n')
    rename = cut['namespace_rename']
    assert retained.count(rename['from']) == rename['occurrences'] == 1
    assert rename['to'] == 'namespace Packing35.PatternPrefixLReview\n'
    reconstructed = (construction['common_preamble_utf8'] + retained.replace(rename['from'], rename['to'])
                     + cut['appended_suffix_utf8']).encode('utf-8')
    assert reconstructed == l_source
    assert cut['theorems'] == modules[-1]['declarations']
    diagnostic = request['symbolic_lookup_diagnostic']
    assert diagnostic['candidate_full_source_sha256'] == CANDIDATE_SHA
    assert diagnostic['candidate_full_source_manifest_sha256'] == CANDIDATE_MANIFEST
    assert diagnostic['prefix_source_manifest_sha256'] == SOURCE_MANIFEST
    assert diagnostic['reports'] == 8 and diagnostic['full_candidate_execution_requested'] is False
    assert diagnostic['explicit_argument_repair_only'] is True and diagnostic['source_bytes_added'] == 17
    recorded_failure = request['previous_diagnostic_failure']
    assert recorded_failure['run_id'] == FAILED_K_RUN and recorded_failure['evidence_commit'] == FAILED_K_HEAD
    assert recorded_failure['raw_receipt']['sha256'] == FAILED_K_RAW_SHA
    assert recorded_failure['artifact_integrity']['sha256'] == FAILED_K_INTEGRITY_SHA
    assert recorded_failure['failed_module_row'] == k_failed
    assert recorded_failure['module_timeout'] is False and recorded_failure['memory_event_counters_zero'] is True
    repair = request['source_repair']
    assert repair['old_call'] == old_call.decode() and repair['new_call'] == new_call.decode()
    assert repair['old_full_source_sha256'] == meta(old_full)['sha256']
    assert repair['new_full_source_sha256'] == CANDIDATE_SHA
    assert repair['changed_full_source_line'] == 834 and repair['observed_k_error_line'] == 842
    assert repair['all_other_full_source_bytes_unchanged'] is True and repair['all_26_headers_reports_unchanged'] is True
    assert extras['PATTERN-V7-EXPLICIT-LOOKUP-SOURCE-REVIEW.json'] == candidate_files['SOURCE_REVIEW.json']
    assert extras['PATTERN-PREFIX-L-SOURCE-REVIEW.json'] == source_files['SOURCE_REVIEW.json']

    analysis = json.loads(extras['BRIDGE-V7-RESULT-ANALYSIS.json'])
    readback = json.loads(extras['bridge-v7-result-readback.json'])
    assert analysis['run_id'] == readback['run_id'] == PRIOR_RUN
    assert analysis['job_id'] == 144886987132 and analysis['raw_receipt_sha256'] == PRIOR_RAW_SHA
    assert analysis['checked_commit'] == readback['checked_commit'] == PRIOR_HEAD
    assert analysis['artifact_integrity_passed'] is True and readback['artifact_integrity_passed'] is True
    assert analysis['primary_failing_theorem'] == 'transposeRaw_parity'
    assert readback['strict_helper_check_passed'] is False and readback['all_git_blobs_modes_sizes_verified'] is True
    k_analysis = json.loads(extras['PATTERN-SYMBOLIC-PREFIX-V1-RESULT-ANALYSIS.json'])
    k_readback = json.loads(extras['pattern-symbolic-prefix-v1-result-readback.json'])
    assert k_analysis['run_id'] == k_readback['run_id'] == FAILED_K_RUN
    assert k_analysis['job_id'] == 144908174897 and k_analysis['raw_receipt_sha256'] == FAILED_K_RAW_SHA
    assert k_analysis['checked_commit'] == k_readback['checked_commit'] == FAILED_K_HEAD
    assert k_analysis['artifact_integrity_passed'] is True and k_readback['artifact_integrity_passed'] is True
    assert k_readback['strict_helper_check_passed'] is False and k_readback['all_git_blobs_modes_sizes_verified'] is True
    assert k_readback['successful_dependency_reports'] == 60 and k_readback['full_pattern_module_checked'] is False
    merge = json.loads(extras['pr119-merge-readback.json'])
    checkpoint = json.loads(extras['pr119-checkpoint-readback.json'])
    assert merge['pr_number'] == 119 and merge['merged'] is True
    assert merge['merge_commit'] == '1bf8158a481d632175f0040d529777605a03e775'
    assert merge['exact_reviewed_merge_tree_matched'] is True and merge['all_expected_paths_matched'] is True
    assert merge['head'] == k_readback['commit'] == 'b0f6193621c0ee979bb333da0b0703a02af18025'
    assert checkpoint['assigned_branch'] == 'research/math-fleet/w10'
    assert checkpoint['parent'] == merge['merge_commit']
    assert checkpoint['commit'] == checkpoint['actual_ref']['object']['sha'] == '232f87f0f1d5d120fcbef07915389cd849854509'
    assert checkpoint['all_new_paths_verified'] is True and checkpoint['parent_blobs_preserved'] == 6474
    for record in (analysis, readback, k_analysis, k_readback, merge, checkpoint):
        for key in ('official_checked', 'full_root_accepted', 'publication_ready'):
            assert record[key] is False

    payload = {}

    def add(path, data):
        assert path not in payload
        rel = PurePosixPath(path)
        assert not rel.is_absolute() and '..' not in rel.parts
        assert path == WORKFLOW or path.startswith(PREFIX + '/' + PACKET + '/') or path.startswith(UPDATE + '/')
        assert not path.lower().endswith(('.zip', '.gz', '.tgz', '.tar', '.zst'))
        text = data.decode('utf-8')
        assert not re.search(r'Automation_[0-9a-f]{32}|BEGIN_FOREGROUND_[A-Za-z0-9]|ghp_[A-Za-z0-9]{20,}', text)
        payload[path] = data

    for name, data in files.items():
        add(PREFIX + '/' + PACKET + '/' + name, data)
    add(WORKFLOW, files['replay.yml'])
    for name, data in source_files.items():
        add(UPDATE + '/' + SOURCE + '/' + name, data)
    for name, data in candidate_files.items():
        add(UPDATE + '/full-candidate/' + CANDIDATE + '/' + name, data)
    for name, data in extras.items():
        add(UPDATE + '/' + name, data)
    status = {
        'recorded_at': datetime.now(timezone.utc).isoformat(), 'parent_expected': args.parent,
        'kind': 'bounded_explicit_lookup_argument_diagnostic_after_actual_K_error',
        'packet': PACKET, 'packet_manifest_sha256': PACKET_MANIFEST,
        'source_manifest_sha256': SOURCE_MANIFEST, 'candidate_manifest_sha256': CANDIDATE_MANIFEST,
        'required_modules': 3, 'required_reports': 68, 'dependency_reports': 60, 'diagnostic_reports': 8,
        'exact_ordered_reports': reports, 'diagnostic_only': True,
        'full_pattern_module_checked': False, 'full_pattern_reports_still_required': 26,
        'full_bridge_reports_still_required': 191,
        'prior_full_run': PRIOR_RUN, 'prior_checked_commit': PRIOR_HEAD,
        'prior_failure_receipt_sha256': PRIOR_RAW_SHA, 'prior_artifact_integrity_sha256': PRIOR_INTEGRITY_SHA,
        'prior_artifact_integrity_passed': True, 'prior_full_helper_check_passed': False,
        'prior_successful_dependency_modules': 11, 'prior_successful_dependency_reports': 165,
        'diagnostic_dependencies_byte_identical_to_actual_v7_passed_sources': True,
        'prior_full_recorded_error': 'transposeRaw_parity: whnf heartbeat limit, source lines823-836',
        'prior_full_failed_module_elapsed_seconds': failed['elapsed_seconds'],
        'individual_failing_step_duration_known': False, 'prior_memory_event_counters_all_zero': True,
        'actual_K_failure_run': FAILED_K_RUN, 'actual_K_checked_commit': FAILED_K_HEAD,
        'actual_K_failure_receipt_sha256': FAILED_K_RAW_SHA,
        'actual_K_artifact_integrity_sha256': FAILED_K_INTEGRITY_SHA,
        'actual_K_artifact_integrity_passed': True, 'actual_K_helper_check_passed': False,
        'actual_K_primary_error': 'GetElem? Nat Nat synthesis at getElem!_pos _ _ hi, K842 columns38-57',
        'actual_K_exit_code': 1, 'actual_K_elapsed_seconds': k_failed['elapsed_seconds'],
        'actual_K_stopped_for': None, 'actual_K_memory_event_counters_all_zero': True,
        'actual_K_reports_credited': 0, 'resource_improvement_asserted': False,
        'exact_source_repair': 'getElem!_pos _ _ hi -> getElem!_pos (Array.ofFn f) j.val hi',
        'all_other_full_candidate_source_bytes_unchanged': True,
        'resource_policy': RESOURCE_POLICY, 'source_policy_changed': False, 'runtime_caps_changed': False,
        'side_candidate': CANDIDATE, 'side_candidate_sha256': CANDIDATE_SHA,
        'side_candidate_in_runtime_request': False, 'side_candidate_kernel_checked': False,
        'integrated_archive_pr': 119, 'integrated_archive_merge_commit': merge['merge_commit'],
        'assigned_checkpoint_commit': checkpoint['commit'],
        'new_hosted_result_observed': False, 'helper_check_passed': False, 'prefix_accepted': False,
        'full_pattern_acceptance': False, 'official_checked': False,
        'full_root_accepted': False, 'publication_ready': False,
        'mathematical_progress_increment_asserted': False, 'state_control_or_target_lease_changed': False,
        'interpretation': 'L retains the first four source proofs, the repaired generic lookup proof '
                          'with explicit collection/index arguments and its three immediate consumers. All3modules/68reports are required. '
                          'This diagnostic does not accept the archived full26-source candidate, '
                          'the full191-report bridge or the official A214294 target.',
    }
    add(UPDATE + '/STATUS.json', encoded(status))
    manifest_path = UPDATE + '/MANIFEST.json'
    add(manifest_path, encoded({
        'parent_expected': args.parent,
        'files': [{'path': name, **meta(data)} for name, data in sorted(payload.items())],
        'self_excluded': manifest_path, 'intended_all_paths_new': False,
        'workflow_replacement_only': WORKFLOW, 'all_nonworkflow_paths_new': True,
        'parent_path_absence_requires_remote_preflight': True, 'diagnostic_only': True,
        'no_archive_binary_payloads': True,
    }))

    # Every input and scope check above completes before any output is written.
    out.mkdir()
    transport.mkdir()
    entries, expected = [], []
    for name, data in sorted(payload.items()):
        target = out / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
        entries.append({'path': name, 'mode': '100644', 'type': 'blob', 'content': data.decode('utf-8')})
        expected.append({'path': name, 'mode': '100644', 'type': 'blob', **meta(data)})
    serialized, chunks = json.dumps(entries, ensure_ascii=False), []
    for number, start in enumerate(range(0, len(serialized), 500000)):
        name = f'tree-text-{number:03d}.jsonpart'
        (transport / name).write_text(serialized[start:start + 500000])
        chunks.append(name)
    index = {
        'parent_expected': args.parent, 'entries': len(entries), 'text_entries': len(entries),
        'text_chunks': chunks, 'blobs': [], 'bytes': sum(row['bytes'] for row in expected),
        'manifest_sha256': meta(payload[manifest_path])['sha256'], 'packet_manifest_sha256': PACKET_MANIFEST,
        'source_manifest_sha256': SOURCE_MANIFEST, 'candidate_manifest_sha256': CANDIDATE_MANIFEST,
        'workflow_added': None, 'workflow_replacement_only': WORKFLOW,
        'intended_all_paths_new': False, 'all_nonworkflow_paths_new': True,
        'parent_path_absence_requires_remote_preflight': True,
        'diagnostic_only': True, 'required_modules': 3, 'required_reports': 68,
        'full_pattern_module_checked': False, 'full_root_accepted': False, 'official_checked': False,
        'no_archive_binary_payloads': True,
    }
    (transport / 'index.json').write_bytes(encoded(index))
    (transport / 'readback-expected.json').write_bytes(encoded(expected))
    print(json.dumps({key: value for key, value in index.items() if key != 'text_chunks'}, indent=2))


if __name__ == '__main__':
    main()
