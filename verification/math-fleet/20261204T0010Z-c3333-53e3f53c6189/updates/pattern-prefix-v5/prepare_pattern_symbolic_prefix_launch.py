#!/usr/bin/env python3
"""Freeze the exact K8 diagnostic and archive its uncompiled full V6 candidate.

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


PACKET = 'hosted-lean-pattern-symbolic-prefix-v1'
PACKET_MANIFEST = 'bf34ad5a4b7619bc0ff552f75a5bd4c32bd244134774aacf893e3eb361442964'
SOURCE = 'c3333-pattern-prefix-diagnostic-v5'
SOURCE_MANIFEST = 'd4b60193420614ca135c4295cb3bf4168b1af0e7d2967450cf91b4f1cc0007d8'
CANDIDATE = 'c3333-pattern-normalization-review-v6'
CANDIDATE_MANIFEST = 'aa25c82353e290a6ebbddf327f35d39c6ebedcb9fef9b4d6d34c560b5279eee2'
K_SHA = '06cb748fe4433cb9c0871dec3aec48736208343441117858a78ed6acdc6f11d7'
CANDIDATE_SHA = 'f5e1470a6a6d976711a4e4c6bdbc4b8e2339e014962d3b3e428cf01c216f4055'
CONSTRUCTION_SHA = 'f6556897ae5f7a6c3dcd79560244d29398fc0897b4f8e98e9b78ecc2aca16095'
REQUEST_SHA = '7c4bf0d567112ad7d7970dd06a22545ae732f5b2b12d03044efe19c87ab7ff98'
DRIVER_SHA = 'e796fd662ce5497e4281aaf280a9f6843a3d0772714b4aee3d8ead4491e77fcf'
WORKFLOW_SHA = 'd1bf679ab4c4399d6847a33f4be9fc912189238ce028ed8728c055911e9da05b'
WORKFLOW = '.github/workflows/c3333-pattern-prefix.yml'
UPDATE = PREFIX + '/updates/pattern-prefix-v5'
BUILDER = 'prepare_pattern_symbolic_prefix_launch.py'
CLOSING = 'PATTERN-SYMBOLIC-PREFIX-V1-CLOSING-REVIEW.json'
PRIOR_RUN = 47287306446
PRIOR_HEAD = '0dea63e172ab4f85897b0bc35847ee1f88653099'
PRIOR_RAW_SHA = '47f4d4cd560abe5093336643efcc11e2ca117d435776e2f3f70a649cdc24d58c'
PRIOR_INTEGRITY_SHA = '4120b31ce4678f62cbee32dda7bcb9bc5e81b33b7093c42a718ac49f6d62dd9f'
PRIOR_REQUEST_SHA = 'c93191fef8350418c16621c751246d4973a9690934f9ee732ef12960601e82d6'
MODULE_NAMES = ['Geometry35', 'PhysicalSymmetry35Review', 'PatternPrefixKReview']
MODULE_COUNTS = [23, 37, 8]
K_NAMES = [
    'catalogRows_size', 'transposeRows_size', 'catalogIndex_bounded',
    'transposeRows_parity', 'transposeRaw_parity', 'transposeRaw_bounded',
    'transposeIndex_involutive', 'transposeIndex_no_fixed',
]
RESOURCE_POLICY = {
    'module_seconds': {'Geometry35': 480, 'PhysicalSymmetry35Review': 300,
                       'PatternPrefixKReview': 180},
    'compile_seconds': 1500, 'source_seconds': 1320, 'audit_reserve_seconds': 180,
    'memory': '6g', 'cpus': 2, 'limits_increased': False,
}
REQUIRED_FILES = {
    'prepare_completed_results.py': '5ffe439b76aa11abd0cf86f21595c89d21d0cb97da36f801a964267d16964e8b',
    'prepare_bridge_update.py': '45e44d5a7d30c023a8e4cc5dec6b5f7c4683889ca06ca2ffdb22b6e1c67475be',
    'PATTERN-V6-SYMBOLIC-LOOKUP-SOURCE-REVIEW.json': '1656ea4ae80419c35b5d22e1d0db13376da8f58d049ab58f77c4d01fdd237772',
    'PATTERN-PREFIX-K-SOURCE-REVIEW.json': '7319a0c6822943dd24bc62e86043c3517dcfb2c99892808a363289e9173fcb33',
    'BRIDGE-V7-RESULT-ANALYSIS.json': '8145409a59972495a5e7c82bbada678959117e1eff7f66511a4bdd24076cebe9',
    'bridge-v7-result-readback.json': '65f4c9ce400a78ee824c534704d23e963f864ccf0a120e7051443517cbd00e89',
    'pr116-merge-readback.json': '761c2d5fd420ac95156cb3ae322c4d6317c937c25bacfd54da4421f645f49f22',
    'pr116-checkpoint-readback.json': '55f619c43967fece5796c1d19c9fccd70dc38500ffe8d481ed476326e8c68de7',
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
    out, transport = ROOT / 'pattern-prefix-launch-v5', ROOT / 'pattern-prefix-transport-v5'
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
    assert request['packet_kind'] == 'hosted_pattern_symbolic_prefix' and request['packet_revision'] == 1
    assert [module['name'] for module in modules] == MODULE_NAMES
    assert [len(module['declarations']) for module in modules] == MODULE_COUNTS
    reports = [name for module in modules for name in module['declarations']]
    assert len(reports) == len(set(reports)) == request['total_theorem_count'] == 68
    assert request['dependency_theorem_count'] == 60 and request['new_theorem_count'] == 8
    assert modules[-1]['declarations'] == ['Packing35.PatternPrefixKReview.' + name for name in K_NAMES]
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
    assert source_files['reference/failed-full-v7-receipt.json'] == prior_raw
    assert candidate_files['reference/failed-full-v7-receipt.json'] == prior_raw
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

    k_source = source_files['PatternPrefixKReview.lean']
    full_source = candidate_files['PatternNormalization35Review.lean']
    assert files[modules[-1]['source']] == k_source
    assert meta(k_source)['sha256'] == modules[-1]['sha256'] == K_SHA
    assert len(k_source) == modules[-1]['bytes'] == 25340
    assert meta(full_source)['sha256'] == CANDIDATE_SHA and len(full_source) == 38927
    assert files['reference/PatternNormalization35Review.v6.lean'] == full_source
    assert source_files['reference/PatternNormalization35Review.v6.lean'] == full_source
    assert source_files['reference/full-v6-MANIFEST.json'] == candidate_files['MANIFEST.json']
    full_inventory = json.loads(candidate_files['theorem-inventory.json'])
    assert full_inventory['theorems'] == old_modules['PatternNormalization35Review']['declarations']
    assert full_inventory['theorem_count'] == full_inventory['axiom_report_count'] == 26
    construction_raw = source_files['prefix-construction.json']
    assert meta(construction_raw)['sha256'] == request['prefix_construction_sha256'] == CONSTRUCTION_SHA
    construction = json.loads(construction_raw)
    assert len(construction['prefixes']) == 1
    cut = construction['prefixes'][0]
    assert cut['cut_end_byte_exclusive'] == 24644 and cut['cut_through_line'] == 875
    retained = full_source[:cut['cut_end_byte_exclusive']].decode('utf-8')
    assert retained.endswith('#check transposeIndex_no_fixed\n')
    rename = cut['namespace_rename']
    assert retained.count(rename['from']) == rename['occurrences'] == 1
    assert rename['to'] == 'namespace Packing35.PatternPrefixKReview\n'
    reconstructed = (construction['common_preamble_utf8'] + retained.replace(rename['from'], rename['to'])
                     + cut['appended_suffix_utf8']).encode('utf-8')
    assert reconstructed == k_source
    assert cut['theorems'] == modules[-1]['declarations']
    diagnostic = request['symbolic_lookup_diagnostic']
    assert diagnostic['candidate_full_source_sha256'] == CANDIDATE_SHA
    assert diagnostic['candidate_full_source_manifest_sha256'] == CANDIDATE_MANIFEST
    assert diagnostic['prefix_source_manifest_sha256'] == SOURCE_MANIFEST
    assert diagnostic['reports'] == 8 and diagnostic['full_candidate_execution_requested'] is False
    assert extras['PATTERN-V6-SYMBOLIC-LOOKUP-SOURCE-REVIEW.json'] == candidate_files['SOURCE_REVIEW.json']
    assert extras['PATTERN-PREFIX-K-SOURCE-REVIEW.json'] == source_files['SOURCE_REVIEW.json']

    analysis = json.loads(extras['BRIDGE-V7-RESULT-ANALYSIS.json'])
    readback = json.loads(extras['bridge-v7-result-readback.json'])
    assert analysis['run_id'] == readback['run_id'] == PRIOR_RUN
    assert analysis['job_id'] == 144886987132 and analysis['raw_receipt_sha256'] == PRIOR_RAW_SHA
    assert analysis['checked_commit'] == readback['checked_commit'] == PRIOR_HEAD
    assert analysis['artifact_integrity_passed'] is True and readback['artifact_integrity_passed'] is True
    assert analysis['primary_failing_theorem'] == 'transposeRaw_parity'
    assert readback['strict_helper_check_passed'] is False and readback['all_git_blobs_modes_sizes_verified'] is True
    merge = json.loads(extras['pr116-merge-readback.json'])
    checkpoint = json.loads(extras['pr116-checkpoint-readback.json'])
    assert merge['pr_number'] == 116 and merge['merged'] is True
    assert merge['merge_commit'] == 'bc6956a682cd33f494bfed73f2d5174bbfda9e56'
    assert merge['exact_reviewed_merge_tree_matched'] is True and merge['all_expected_paths_matched'] is True
    assert merge['head'] == readback['commit'] == '469b1d0dd530aaa88240fe50545e4724ac0a9515'
    assert checkpoint['assigned_branch'] == 'research/math-fleet/w10'
    assert checkpoint['parent'] == merge['merge_commit']
    assert checkpoint['commit'] == checkpoint['actual_ref']['object']['sha'] == '9e0b489c0f181024eee028240cc30d1f5b427293'
    assert checkpoint['all_new_paths_verified'] is True and checkpoint['parent_blobs_preserved'] == 6232
    for record in (analysis, readback, merge, checkpoint):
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
        'kind': 'bounded_symbolic_lookup_diagnostic_after_actual_theorem_five_error',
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
        'primary_recorded_error': 'transposeRaw_parity: whnf heartbeat limit, source lines823-836',
        'whole_failed_module_elapsed_seconds': failed['elapsed_seconds'],
        'individual_failing_step_duration_known': False, 'prior_memory_event_counters_all_zero': True,
        'resource_policy': RESOURCE_POLICY, 'source_policy_changed': False, 'runtime_caps_changed': False,
        'side_candidate': CANDIDATE, 'side_candidate_sha256': CANDIDATE_SHA,
        'side_candidate_in_runtime_request': False, 'side_candidate_kernel_checked': False,
        'integrated_archive_pr': 116, 'integrated_archive_merge_commit': merge['merge_commit'],
        'assigned_checkpoint_commit': checkpoint['commit'],
        'new_hosted_result_observed': False, 'helper_check_passed': False, 'prefix_accepted': False,
        'full_pattern_acceptance': False, 'official_checked': False,
        'full_root_accepted': False, 'publication_ready': False,
        'mathematical_progress_increment_asserted': False, 'state_control_or_target_lease_changed': False,
        'interpretation': 'K retains the first four source proofs, the repaired generic lookup proof '
                          'and its three immediate consumers. All3modules/68reports are required. '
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
