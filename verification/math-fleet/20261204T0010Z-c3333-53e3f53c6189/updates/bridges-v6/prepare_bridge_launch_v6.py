#!/usr/bin/env python3
"""Freeze the observed Pattern parity repair without duplicating prior artifacts."""
import argparse
import json
import re
from datetime import datetime, timezone
from prepare_bridge_update import ROOT, PREFIX, frozen, meta, encoded


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--parent', required=True)
    p.add_argument('--packet-manifest-sha256', required=True)
    p.add_argument('--source-manifest-sha256', required=True)
    a = p.parse_args()
    assert re.fullmatch(r'[0-9a-f]{40}', a.parent)
    for value in (a.packet_manifest_sha256, a.source_manifest_sha256):
        assert re.fullmatch(r'[0-9a-f]{64}', value)
    packet, source = 'hosted-lean-bridges-v6', 'c3333-pattern-normalization-review-v4'
    files = frozen(packet, a.packet_manifest_sha256)
    source_files = frozen(source, a.source_manifest_sha256)
    request = json.loads(files['helper-request.json'])
    old_request = json.loads((ROOT / 'hosted-lean-bridges-v5/helper-request.json').read_bytes())
    assert len(request['modules']) == len(old_request['modules']) == 12
    assert [m['name'] for m in request['modules']] == [m['name'] for m in old_request['modules']]
    assert request['pins'] == old_request['pins']
    old_names = [n for m in old_request['modules'] for n in m['declarations']]
    new_names = [n for m in request['modules'] for n in m['declarations']]
    assert len(old_names) == len(set(old_names)) == 189
    assert len(new_names) == len(set(new_names)) == 191
    assert [n for n in new_names if n in set(old_names)] == old_names
    assert set(new_names) - set(old_names) == {
        'Packing35.PatternNormalizationReview.transposeRows_parity',
        'Packing35.PatternNormalizationReview.transposeRaw_parity'}
    prior_raw = (ROOT / 'bridge-observations/47266297729/recovered/research-helper-receipt.json').read_bytes()
    assert meta(prior_raw)['sha256'] == 'dfcd690e208999dbfab1e7a9196c4234c84fc09235362f90d444e978c27fe984'
    prior = json.loads(prior_raw)
    ledger = {r['module']: r for r in prior['compile_ledger']['modules']}
    assert prior['helper_check_passed'] is False
    pattern = 'PatternNormalization35Review'
    assert sum(r['kernel_compile_success'] is True for r in ledger.values()) == 11
    for m, old in zip(request['modules'], old_request['modules']):
        data = files[m['source']]
        assert meta(data)['sha256'] == m['sha256'] and len(data) == m['bytes']
        if m['name'] == pattern:
            assert data == source_files[pattern + '.lean']
            assert len(m['declarations']) == 26
        else:
            assert ledger[m['name']]['kernel_compile_success'] is True
            assert meta(data)['sha256'] == ledger[m['name']]['source_sha256'] == old['sha256']
            assert data == (ROOT / 'hosted-lean-bridges-v5' / old['source']).read_bytes()
            assert m['declarations'] == old['declarations']
    diagnostic_raw = (ROOT / 'bridge-observations/47272520641/recovered/research-helper-receipt.json').read_bytes()
    assert meta(diagnostic_raw)['sha256'] == '1fb935b2e54ef58c1c06aeab5892a6be0f512deb77eff2c0edbd4a6ea1f484f2'
    diagnostic = json.loads(diagnostic_raw)
    assert diagnostic['evidence_commit'] == '6aef4870d16b302016dbd51dbb19d425e656411f'
    assert diagnostic['helper_check_passed'] is False
    diagnostic_integrity = json.loads((ROOT / 'bridge-observations/47272520641/artifact-integrity.json').read_bytes())
    assert diagnostic_integrity['integrity_passed'] is True
    assert diagnostic_integrity['raw_receipt_sha256'] == meta(diagnostic_raw)['sha256']
    assert diagnostic_integrity['failed_modules'] == ['PatternPrefixDReview', 'PatternPrefixEReview']
    out, transport = ROOT / 'bridge-launch-v6', ROOT / 'bridge-launch-transport-v6'
    assert not out.exists() and not transport.exists(), 'Refusing to overwrite a frozen launch'
    workflow = '.github/workflows/c3333-independent-bridges.yml'
    update = PREFIX + '/updates/bridges-v6'
    payload = {}

    def add(path, data):
        assert path not in payload
        assert path == workflow or path.startswith(PREFIX + '/')
        assert not path.endswith(('.zip', '.gz'))
        text = data.decode('utf-8')
        assert not re.search(r'Automation_[0-9a-f]{32}|BEGIN_FOREGROUND_[A-Za-z0-9]|ghp_[A-Za-z0-9]{20,}', text)
        payload[path] = data

    for name, data in files.items():
        add(PREFIX + '/' + packet + '/' + name, data)
    add(workflow, files['replay.yml'])
    for name, data in source_files.items():
        add(update + '/repairs/' + source + '/' + name, data)
    for name in ['prepare_bridge_launch_v6.py', 'prepare_bridge_update.py',
                 'prepare_completed_results.py', 'V6-CLOSING-REVIEW.json',
                 'prefix-result-v1-readback.json', 'prefix-result-v2-readback.json',
                 'PATTERN-PREFIX-V2-RESULT-ANALYSIS.json',
                 'prefix-integration-pr-body-diagnostics.md']:
        add(update + '/' + name, (ROOT / name).read_bytes())
    status = {
        'recorded_at': datetime.now(timezone.utc).isoformat(), 'parent_expected': a.parent,
        'kind': 'observed_pattern_involution_resource_repair', 'packet': packet,
        'packet_manifest_sha256': a.packet_manifest_sha256,
        'source_manifest_sha256': a.source_manifest_sha256,
        'required_modules': 12, 'required_reports': 191, 'original_reports_retained': 189,
        'added_explicit_parity_helpers': 2, 'original_pattern_theorems_retained': 24,
        'eleven_previously_successful_sources_unchanged': True,
        'prior_full_bridge_run': 47266297729,
        'prior_full_bridge_receipt_sha256': meta(prior_raw)['sha256'],
        'observed_diagnostic_failure_run': 47272520641,
        'observed_diagnostic_receipt_sha256': meta(diagnostic_raw)['sha256'],
        'new_hosted_result_observed': False, 'helper_check_passed': False,
        'official_checked': False, 'full_root_accepted': False, 'publication_ready': False,
        'state_control_or_target_lease_changed': False,
        'existing_worker_integration_pr': 92,
        'prior_artifact_zips_duplicated': False,
        'interpretation': 'The exact C prefix passed; D and E were independently killed with OOM events. '
                          'The new full-source parity proof must pass the complete 191-report audit before '
                          'any new helper acceptance is asserted. Source tables and original theorem '
                          'statements remain fixed; no A214294 full-target claim is made.'}
    add(update + '/STATUS.json', encoded(status))
    manifest_path = update + '/MANIFEST.json'
    manifest = {'parent_expected': a.parent, 'files': [{'path': n, **meta(d)} for n,d in sorted(payload.items())],
                'self_excluded': manifest_path, 'workflow_replacement_only': workflow,
                'all_nonworkflow_paths_new': True, 'remote_path_absence_preflight_required': True}
    add(manifest_path, encoded(manifest))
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
    for i,start in enumerate(range(0,len(serialized),500000)):
        name = f'tree-text-{i:03d}.jsonpart'
        (transport / name).write_text(serialized[start:start+500000])
        chunks.append(name)
    index = {'parent_expected': a.parent, 'entries': len(entries), 'text_entries': len(entries),
             'text_chunks': chunks, 'blobs': [], 'bytes': sum(x['bytes'] for x in expected),
             'manifest_sha256': meta(payload[manifest_path])['sha256'],
             'packet_manifest_sha256': a.packet_manifest_sha256,
             'workflow_replacement_only': workflow, 'all_nonworkflow_paths_new': True,
             'required_modules': 12, 'required_reports': 191}
    (transport / 'index.json').write_bytes(encoded(index))
    (transport / 'readback-expected.json').write_bytes(encoded(expected))
    print(json.dumps({k:v for k,v in index.items() if k != 'text_chunks'}, indent=2))


if __name__ == '__main__':
    main()
