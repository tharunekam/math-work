#!/usr/bin/env python3
"""Freeze exact diagnostic prefixes without weakening the full weighted check."""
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
    args = p.parse_args()
    assert re.fullmatch(r'[0-9a-f]{40}', args.parent)
    assert all(re.fullmatch(r'[0-9a-f]{64}', v) for v in
               [args.packet_manifest_sha256, args.source_manifest_sha256])
    packet, source = 'hosted-lean-weighted-prefix-v1', 'c3333-weighted-prefix-preparation-v1'
    files, sources = frozen(packet, args.packet_manifest_sha256), frozen(source, args.source_manifest_sha256)
    request = json.loads(files['helper-request.json'])
    old_request = json.loads((ROOT / 'hosted-lean-signed-gates-v2/helper-request.json').read_bytes())
    weighted_request = json.loads((ROOT / 'hosted-lean-weighted-network-v2/helper-request.json').read_bytes())
    modules, old = request['modules'], old_request['modules']
    prefix_names = ['WeightedNetwork35ReviewPrefix' + c for c in 'ABC']
    assert [m['name'] for m in modules] == [m['name'] for m in old] + prefix_names
    assert [len(m['declarations']) for m in modules] == [23, 7, 7, 6, 11, 1, 7, 8]
    assert len({n for m in modules for n in m['declarations']}) == 70
    assert request['pins'] == old_request['pins'] == weighted_request['pins']
    assert request['diagnostic_only'] is True and request['full_weighted_module_checked'] is False
    prior_raw = (ROOT / 'bridge-observations/47267141299/recovered/research-helper-receipt.json').read_bytes()
    prior_hash = 'dcaa3b3f00c8f857024f5ffb629d0f655a531e8069c390057a11f294cc3e89f8'
    assert meta(prior_raw)['sha256'] == prior_hash
    prior = json.loads(prior_raw)
    assert prior['helper_check_passed'] is True and prior['module_count'] == 5 and prior['theorem_count'] == 54
    assert prior['evidence_commit'] == 'a78be2d1a88df4fb667b658f2b2dcf30b2e5360e'
    ledger = {r['module']: r for r in prior['compile_ledger']['modules']}
    for m, previous in zip(modules[:5], old):
        data = files[m['source']]
        assert data == (ROOT / 'hosted-lean-signed-gates-v2' / previous['source']).read_bytes()
        assert meta(data)['sha256'] == m['sha256'] == previous['sha256'] == ledger[m['name']]['source_sha256']
        assert len(data) == m['bytes'] and m['declarations'] == previous['declarations']
        assert ledger[m['name']]['kernel_compile_success'] is True
    full_names = weighted_request['modules'][-1]['declarations']
    assert len(full_names) == 11
    for letter, count, m in zip('ABC', [1, 7, 8], modules[5:]):
        assert m['declarations'] == [n.replace('Packing35.WeightedNetworkReview.',
            'Packing35.WeightedPrefix' + letter + 'Review.') for n in full_names[:count]]
        data = files[m['source']]
        assert data == sources[m['name'] + '.lean']
        assert len(data) == m['bytes'] and meta(data)['sha256'] == m['sha256']
    failure_raw = (ROOT / 'bridge-observations/47278861761/recovered/research-helper-receipt.json').read_bytes()
    failure_hash = 'd2fa6a3c7d1eac358769735961eafaa38e14350ce306a7ec28f9d460d09f32aa'
    assert meta(failure_raw)['sha256'] == failure_hash
    failure = json.loads(failure_raw)
    assert failure['helper_check_passed'] is False
    assert failure['evidence_commit'] == '59aef16cf812f8cc2c9683643b30ae83f4a2c7fe'
    assert failure['module_count'] == 6 and failure['theorem_count'] == 65
    integrity = json.loads((ROOT / 'bridge-observations/47278861761/artifact-integrity.json').read_bytes())
    assert integrity['integrity_passed'] is True and integrity['raw_receipt_sha256'] == failure_hash
    workflow = '.github/workflows/c3333-weighted-prefix.yml'
    update = PREFIX + '/updates/weighted-prefix-v1'
    out, transport = ROOT / 'weighted-prefix-launch-v1', ROOT / 'weighted-prefix-transport-v1'
    assert not out.exists() and not transport.exists(), 'Refusing a frozen launch overwrite'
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
    for name, data in sources.items():
        add(update + '/source/' + name, data)
    for name in ['prepare_weighted_prefix_launch.py', 'prepare_bridge_update.py', 'prepare_completed_results.py',
                 'WEIGHTED-PREFIX-V1-CLOSING-REVIEW.json', 'WEIGHTED-NETWORK-V2-RESULT-ANALYSIS.json',
                 'triple-results-weighted2-prefix3-cross1-readback.json', 'pr108-merge-readback.json',
                 'pr108-checkpoint-readback.json']:
        add(update + '/' + name, (ROOT / name).read_bytes())
    status = {'recorded_at': datetime.now(timezone.utc).isoformat(), 'parent_expected': args.parent,
              'kind': 'exact_weighted_prefix_diagnostic_request', 'packet': packet,
              'packet_manifest_sha256': args.packet_manifest_sha256,
              'source_manifest_sha256': args.source_manifest_sha256,
              'required_modules': 8, 'required_reports': 70, 'dependency_reports': 54,
              'diagnostic_reports': 16, 'diagnostic_only': True,
              'full_weighted_module_checked': False, 'full_weighted_acceptance': False,
              'full_weighted_reports_still_required': 11, 'full_request_reports_still_required': 65,
              'prior_successful_dependency_run': 47267141299, 'prior_failure_run': 47278861761,
              'prior_failure_receipt_sha256': failure_hash, 'new_hosted_result_observed': False,
              'mathematical_progress_increment_asserted': False,
              'official_checked': False, 'full_root_accepted': False, 'publication_ready': False,
              'state_control_or_target_lease_changed': False,
              'interpretation': 'A ends at first-level conservation; B after six levels and telescoping; '
                                'C after exact formula equality. These distinct-namespace copies locate '
                                'resource or compiler boundaries; they neither replace the full weighted '
                                'proof nor establish a previously unknown internal failure location.'}
    add(update + '/STATUS.json', encoded(status))
    manifest_path = update + '/MANIFEST.json'
    add(manifest_path, encoded({'parent_expected': args.parent,
        'files': [{'path': n, **meta(data)} for n, data in sorted(payload.items())],
        'self_excluded': manifest_path, 'intended_all_paths_new': True,
        'remote_path_absence_preflight_required': True}))
    out.mkdir()
    transport.mkdir()
    entries, expected = [], []
    for name, data in sorted(payload.items()):
        path = out / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        entries.append({'path': name, 'mode': '100644', 'type': 'blob', 'content': data.decode('utf-8')})
        expected.append({'path': name, 'mode': '100644', 'type': 'blob', **meta(data)})
    serialized, chunks = json.dumps(entries, ensure_ascii=False), []
    for i, start in enumerate(range(0, len(serialized), 500000)):
        name = f'tree-text-{i:03d}.jsonpart'
        (transport / name).write_text(serialized[start:start + 500000])
        chunks.append(name)
    index = {'parent_expected': args.parent, 'entries': len(entries), 'text_entries': len(entries),
             'text_chunks': chunks, 'blobs': [], 'bytes': sum(e['bytes'] for e in expected),
             'manifest_sha256': meta(payload[manifest_path])['sha256'],
             'packet_manifest_sha256': args.packet_manifest_sha256,
             'workflow_added': workflow, 'intended_all_paths_new': True,
             'required_modules': 8, 'required_reports': 70, 'diagnostic_only': True}
    (transport / 'index.json').write_bytes(encoded(index))
    (transport / 'readback-expected.json').write_bytes(encoded(expected))
    print(json.dumps({k: v for k, v in index.items() if k != 'text_chunks'}, indent=2))


if __name__ == '__main__':
    main()
