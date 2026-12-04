#!/usr/bin/env python3
"""Freeze the full 191-report bridge after the genuine candidate parity prefix pass."""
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
    assert args.source_manifest_sha256 == '52461165f3940f59ea19bdebb5f16881d51d1903f0bc42279b883c10b096ce9b'
    packet, source = 'hosted-lean-bridges-v7', 'c3333-pattern-normalization-review-v5'
    files = frozen(packet, args.packet_manifest_sha256)
    source_files = frozen(source, args.source_manifest_sha256)
    request = json.loads(files['helper-request.json'])
    old_request = json.loads((ROOT / 'hosted-lean-bridges-v6/helper-request.json').read_bytes())
    assert len(request['modules']) == len(old_request['modules']) == 12
    assert [m['name'] for m in request['modules']] == [m['name'] for m in old_request['modules']]
    assert request['pins'] == old_request['pins']
    old_names = [n for m in old_request['modules'] for n in m['declarations']]
    new_names = [n for m in request['modules'] for n in m['declarations']]
    assert len(old_names) == len(set(old_names)) == 191
    assert new_names == old_names
    prior_raw = (ROOT / 'bridge-observations/47274716696/recovered/research-helper-receipt.json').read_bytes()
    assert meta(prior_raw)['sha256'] == 'bb42e2bf84768b3b2f1f5b239fc73783e58f4ef8f6e8da3b4b397b5a2cb58871'
    prior = json.loads(prior_raw)
    assert prior['helper_check_passed'] is False
    assert prior['evidence_commit'] == 'd560b54641fa42cf24e2a841edbb47b043f151b4'
    assert prior['module_count'] == 12 and prior['theorem_count'] == 191
    prior_integrity = json.loads((ROOT / 'bridge-observations/47274716696/artifact-integrity.json').read_bytes())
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
            assert meta(data)['sha256'] == '8e5d585dce3f77e009c2a351971c7aabe7458b30d4a4a513547603f92ff390f8'
        else:
            assert ledger[module['name']]['kernel_compile_success'] is True
            assert meta(data)['sha256'] == ledger[module['name']]['source_sha256'] == old['sha256']
            assert data == (ROOT / 'hosted-lean-bridges-v6' / old['source']).read_bytes()
    paired_raw = (ROOT / 'bridge-observations/47284851292/recovered/research-helper-receipt.json').read_bytes()
    assert meta(paired_raw)['sha256'] == '4449a68568b0113068d2d3ea78e735b597d8251045335ca3c99443644d9d2a76'
    paired = json.loads(paired_raw)
    assert paired['helper_check_passed'] is False
    assert paired['evidence_commit'] == 'c071ff6432afb9c87ad57b02fed38ec996c631ae'
    assert paired['module_count'] == 4 and paired['theorem_count'] == 68
    pair_ledger = {row['module']: row for row in paired['compile_ledger']['modules']}
    candidate = pair_ledger['PatternPrefixJReview']
    baseline = pair_ledger['PatternPrefixIReview']
    assert candidate['kernel_compile_success'] is True and candidate['exit_code'] == 0
    assert candidate['source_sha256'] == '35fa5fd9b91e2b271cd78a5d6e1242f894609189530a5a8b28a14afabea798c8'
    assert baseline['kernel_compile_success'] is False and baseline['exit_code'] == -9
    assert candidate['cgroup_memory_events_before'] == candidate['cgroup_memory_events_after']
    pair_integrity = json.loads((ROOT / 'bridge-observations/47284851292/artifact-integrity.json').read_bytes())
    assert pair_integrity['integrity_passed'] is True
    assert pair_integrity['raw_receipt_sha256'] == meta(paired_raw)['sha256']
    assert pair_integrity['audit_scope'] == 'successful_modules_only'
    assert pair_integrity['axiom_report_count'] == 64
    assert pair_integrity['failed_modules'] == ['PatternPrefixIReview']
    assert not pair_integrity['skipped_modules']
    out, transport = ROOT / 'bridge-launch-v7', ROOT / 'bridge-launch-transport-v7'
    assert not out.exists() and not transport.exists(), 'Refusing to overwrite a frozen launch'
    workflow = '.github/workflows/c3333-independent-bridges.yml'
    update = PREFIX + '/updates/bridges-v7'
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
    for name in ['prepare_bridge_launch_v7.py', 'prepare_bridge_update.py',
                 'prepare_completed_results.py', 'V7-CLOSING-REVIEW.json',
                 'pr112-merge-readback.json', 'pr112-checkpoint-readback.json',
                 'parity-v1-readback.json', 'parity-v1-result-readback.json',
                 'PATTERN-PARITY-V1-RESULT-ANALYSIS.json',
                 'PATTERN-PARITY-V1-CLOSING-REVIEW.json', 'BRIDGE-V6-RESULT-ANALYSIS.json']:
        add(update + '/' + name, (ROOT / name).read_bytes())
    status = {
        'recorded_at': datetime.now(timezone.utc).isoformat(), 'parent_expected': args.parent,
        'kind': 'full_pattern_bridge_after_checked_parity_prefix', 'packet': packet,
        'packet_manifest_sha256': args.packet_manifest_sha256,
        'source_manifest_sha256': args.source_manifest_sha256,
        'required_modules': 12, 'required_reports': 191,
        'all_prior_191_report_names_unchanged': True,
        'full_pattern_reports_required': 26,
        'eleven_previously_successful_sources_unchanged': True,
        'prior_full_bridge_run': 47274716696,
        'prior_full_bridge_receipt_sha256': meta(prior_raw)['sha256'],
        'paired_diagnostic_run': 47284851292,
        'paired_diagnostic_receipt_sha256': meta(paired_raw)['sha256'],
        'paired_strict_request_passed': False,
        'candidate_four_report_prefix_kernel_compiled': True,
        'candidate_prefix_elapsed_seconds': candidate['elapsed_seconds'],
        'new_hosted_result_observed': False, 'helper_check_passed': False,
        'full_pattern_acceptance': False,
        'official_checked': False, 'full_root_accepted': False, 'publication_ready': False,
        'state_control_or_target_lease_changed': False,
        'previous_worker_integration_pr': 112, 'previous_worker_integration_merged': True,
        'prior_artifact_zips_duplicated': False,
        'interpretation': 'The candidate parity prefix genuinely compiled while the baseline was OOM-killed. '
                          'The exact full V5 source must now pass all26 Pattern reports and the complete191-report '
                          'bridge audit under the unchanged limits. No full Pattern or A214294 acceptance is inferred '
                          'from the four-statement diagnostic prefix.'}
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
