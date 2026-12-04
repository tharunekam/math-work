#!/usr/bin/env python3
"""Freeze the full 191-report bridge only after genuine complete L8 diagnostic acceptance."""
import argparse
import json
import re
from datetime import datetime, timezone
from prepare_bridge_update import ROOT, PREFIX, frozen, meta, encoded


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--parent', required=True)
    parser.add_argument('--packet-manifest-sha256', required=True)
    parser.add_argument('--source-manifest-sha256', required=True)
    args = parser.parse_args()
    assert re.fullmatch(r'[0-9a-f]{40}', args.parent)
    for value in (args.packet_manifest_sha256, args.source_manifest_sha256):
        assert re.fullmatch(r'[0-9a-f]{64}', value)
    assert args.source_manifest_sha256 == 'd4847267b30d2fef4ab8bb242412ed5f96fbe01853d763109d583ba908a85836'
    packet, source = 'hosted-lean-bridges-v8', 'c3333-pattern-normalization-review-v7'
    files = frozen(packet, args.packet_manifest_sha256)
    closing = json.loads((ROOT / 'V8-CLOSING-REVIEW.json').read_bytes())
    assert closing['closing_review_passed'] is True
    assert closing['packet_manifest_sha256'] == args.packet_manifest_sha256
    assert closing['launch_builder']['sha256'] == meta((ROOT / 'prepare_bridge_launch_v8.py').read_bytes())['sha256']
    source_files = frozen(source, args.source_manifest_sha256)
    request = json.loads(files['helper-request.json'])
    old_request = json.loads((ROOT / 'hosted-lean-bridges-v7/helper-request.json').read_bytes())
    assert len(request['modules']) == len(old_request['modules']) == 12
    assert [m['name'] for m in request['modules']] == [m['name'] for m in old_request['modules']]
    assert request['pins'] == old_request['pins']
    old_names = [n for m in old_request['modules'] for n in m['declarations']]
    new_names = [n for m in request['modules'] for n in m['declarations']]
    assert len(old_names) == len(set(old_names)) == 191
    assert new_names == old_names
    prior_raw = (ROOT / 'bridge-observations/47287306446/recovered/research-helper-receipt.json').read_bytes()
    assert meta(prior_raw)['sha256'] == '47f4d4cd560abe5093336643efcc11e2ca117d435776e2f3f70a649cdc24d58c'
    prior = json.loads(prior_raw)
    assert prior['helper_check_passed'] is False
    assert prior['evidence_commit'] == '0dea63e172ab4f85897b0bc35847ee1f88653099'
    assert prior['module_count'] == 12 and prior['theorem_count'] == 191
    prior_integrity = json.loads((ROOT / 'bridge-observations/47287306446/artifact-integrity.json').read_bytes())
    assert prior_integrity['integrity_passed'] is True
    assert prior_integrity['raw_receipt_sha256'] == meta(prior_raw)['sha256']
    ledger = {row['module']: row for row in prior['compile_ledger']['modules']}
    assert sum(row['kernel_compile_success'] is True for row in ledger.values()) == 11
    pattern = 'PatternNormalization35Review'
    for module, old in zip(request['modules'], old_request['modules']):
        data = files[module['source']]
        assert meta(data)['sha256'] == module['sha256'] and len(data) == module['bytes']
        assert module['declarations'] == old['declarations']
        if module['name'] == pattern:
            assert len(module['declarations']) == 26
            assert data == source_files[pattern + '.lean']
            assert meta(data)['sha256'] == 'cd45b005755ffb61a1978202db826100503360cd41fc8adb7ab871d017c13265'
        else:
            assert ledger[module['name']]['kernel_compile_success'] is True
            assert meta(data)['sha256'] == ledger[module['name']]['source_sha256'] == old['sha256']
            assert data == (ROOT / 'hosted-lean-bridges-v7' / old['source']).read_bytes()
    l_obs = ROOT / 'bridge-observations/47296906916'
    l_raw = (l_obs / 'recovered/research-helper-receipt.json').read_bytes()
    assert meta(l_raw)['sha256'] == 'dddecee91dfdaa2a8e97f8655f7be8aeb190f5fe220df9021296332aa161a7af'
    l_receipt = json.loads(l_raw)
    l_recovery = json.loads((l_obs / 'recovered/receipt-readback.json').read_bytes())
    l_integrity = json.loads((l_obs / 'artifact-integrity.json').read_bytes())
    assert l_receipt['helper_check_passed'] is True and l_recovery['passed'] is True
    assert len(l_recovery['gates']) == 23 and all(l_recovery['gates'].values())
    assert l_integrity['integrity_passed'] and l_integrity['hosted_helper_check_passed']
    assert l_integrity['raw_receipt_sha256'] == meta(l_raw)['sha256']
    assert l_receipt['evidence_commit'] == l_integrity['commit'] == 'bb287f39c9347eebc77febb8d43ddbe2cc3eb8dd'
    assert l_receipt['module_count'] == 3 and l_receipt['theorem_count'] == 68
    assert l_integrity['axiom_report_count'] == 68 and l_integrity['audit_scope'] == 'all_modules'
    assert not l_integrity['failed_modules'] and not l_integrity['skipped_modules']
    candidate = l_receipt['compile_ledger']['modules'][-1]
    assert candidate['module'] == 'PatternPrefixLReview' and candidate['kernel_compile_success'] is True
    assert candidate['source_sha256'] == '90ecb931f9cd6480a7ef9ac4ff39755adb7b91ba2ad5171659929d87aa7bbe70'
    assert l_receipt['request_sha256'] == meta((ROOT / 'hosted-lean-pattern-symbolic-prefix-v2/helper-request.json').read_bytes())['sha256']
    out, transport = ROOT / 'bridge-launch-v8', ROOT / 'bridge-launch-transport-v8'
    assert not out.exists() and not transport.exists(), 'Refusing to overwrite a frozen launch'
    workflow = '.github/workflows/c3333-independent-bridges.yml'
    update = PREFIX + '/updates/bridges-v8'
    payload = {}

    def add(path, data):
        assert path not in payload and (path == workflow or path.startswith(PREFIX + '/'))
        assert not path.endswith(('.zip', '.gz'))
        text = data.decode('utf-8')
        assert not re.search(r'Automation_[0-9a-f]{32}|BEGIN_FOREGROUND_[A-Za-z0-9]|ghp_[A-Za-z0-9]{20,}', text)
        payload[path] = data

    for name, data in files.items():
        add(PREFIX + '/' + packet + '/' + name, data)
    add(workflow, files['replay.yml'])
    for name, data in source_files.items():
        add(update + '/repairs/' + source + '/' + name, data)
    for name in ['prepare_bridge_launch_v8.py', 'prepare_bridge_update.py',
                 'prepare_completed_results.py', 'V8-CLOSING-REVIEW.json',
                 'pr119-merge-readback.json', 'pr119-checkpoint-readback.json', 'pr120-merge-readback.json',
                 'pattern-symbolic-prefix-v2-readback.json', 'pattern-symbolic-prefix-v2-result-readback.json',
                 'PATTERN-SYMBOLIC-PREFIX-V2-RESULT-ANALYSIS.json',
                 'PATTERN-SYMBOLIC-PREFIX-V2-CLOSING-REVIEW.json', 'BRIDGE-V7-RESULT-ANALYSIS.json']:
        add(update + '/' + name, (ROOT / name).read_bytes())
    status = {
        'recorded_at': datetime.now(timezone.utc).isoformat(), 'parent_expected': args.parent,
        'kind': 'full_pattern_bridge_after_checked_lookup_neighborhood', 'packet': packet,
        'packet_manifest_sha256': args.packet_manifest_sha256,
        'source_manifest_sha256': args.source_manifest_sha256,
        'required_modules': 12, 'required_reports': 191,
        'all_prior_191_report_names_unchanged': True,
        'full_pattern_reports_required': 26,
        'eleven_previously_successful_sources_unchanged': True,
        'prior_full_bridge_run': 47287306446,
        'prior_full_bridge_receipt_sha256': meta(prior_raw)['sha256'],
        'L8_diagnostic_run': 47296906916, 'L8_diagnostic_receipt_sha256': meta(l_raw)['sha256'],
        'L8_complete_diagnostic_passed': True, 'candidate_eight_report_prefix_kernel_compiled': True,
        'candidate_prefix_elapsed_seconds': candidate['elapsed_seconds'],
        'new_hosted_result_observed': False, 'helper_check_passed': False,
        'full_pattern_acceptance': False,
        'official_checked': False, 'full_root_accepted': False, 'publication_ready': False,
        'state_control_or_target_lease_changed': False,
        'previous_worker_integration_pr': 120, 'previous_worker_integration_merged': True,
        'prior_artifact_zips_duplicated': False,
        'interpretation': 'The bounded L8 request is accepted. The exact full V7 candidate remains unaccepted until all26 Pattern declarations and all191 bridge reports pass the full request under unchanged limits.'}
    add(update + '/STATUS.json', encoded(status))
    manifest_path = update + '/MANIFEST.json'
    add(manifest_path, encoded({'parent_expected': args.parent,
        'files': [{'path': name, **meta(data)} for name, data in sorted(payload.items())],
        'self_excluded': manifest_path, 'workflow_replacement_only': workflow,
        'all_nonworkflow_paths_new': True, 'remote_path_absence_preflight_required': True}))
    out.mkdir()
    transport.mkdir()
    entries, expected = [], []
    for name, data in sorted(payload.items()):
        path = out / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        entries.append({'path': name, 'mode': '100644', 'type': 'blob', 'content': data.decode('utf-8')})
        expected.append({'path': name, 'mode': '100644', 'type': 'blob', **meta(data)})
    serialized = json.dumps(entries, ensure_ascii=False)
    chunks = []
    for index, start in enumerate(range(0, len(serialized), 500000)):
        name = f'tree-text-{index:03d}.jsonpart'
        (transport / name).write_text(serialized[start:start + 500000])
        chunks.append(name)
    index = {'parent_expected': args.parent, 'entries': len(entries), 'text_entries': len(entries),
             'text_chunks': chunks, 'blobs': [], 'bytes': sum(row['bytes'] for row in expected),
             'manifest_sha256': meta(payload[manifest_path])['sha256'],
             'packet_manifest_sha256': args.packet_manifest_sha256,
             'workflow_replacement_only': workflow, 'all_nonworkflow_paths_new': True,
             'required_modules': 12, 'required_reports': 191}
    (transport / 'index.json').write_bytes(encoded(index))
    (transport / 'readback-expected.json').write_bytes(encoded(expected))
    print(json.dumps({key: value for key, value in index.items() if key != 'text_chunks'}, indent=2))


if __name__ == '__main__':
    main()
