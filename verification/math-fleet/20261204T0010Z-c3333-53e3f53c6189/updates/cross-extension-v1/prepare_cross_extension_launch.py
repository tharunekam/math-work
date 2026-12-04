#!/usr/bin/env python3
"""Freeze the bounded fresh-variable extension check from accepted dependencies."""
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
    assert all(re.fullmatch(r'[0-9a-f]{64}', v) for v in
               [args.packet_manifest_sha256, args.source_manifest_sha256])
    packet = 'hosted-lean-cross-extension-v1'
    source = 'c3333-cross-extension-preparation-v2'
    files = frozen(packet, args.packet_manifest_sha256)
    source_files = frozen(source, args.source_manifest_sha256)
    request = json.loads(files['helper-request.json'])
    prior_request = json.loads((ROOT / 'hosted-lean-signed-gates-v2/helper-request.json').read_bytes())
    prior_modules, modules = prior_request['modules'], request['modules']
    names = ['positive_literal', 'writeFresh_sum', 'writeFresh_carry', 'writeFresh_old',
             'writeFresh_literal', 'writeFresh_formula', 'half_fresh_extension',
             'full_fresh_extension', 'seven_bits_three_iff']
    assert [m['name'] for m in modules] == [m['name'] for m in prior_modules] + ['CrossExtension35Review']
    assert [len(m['declarations']) for m in modules] == [23, 7, 7, 6, 11, 9]
    assert request['pins'] == prior_request['pins']
    assert [m['declarations'] for m in modules[:5]] == [m['declarations'] for m in prior_modules]
    assert modules[-1]['declarations'] == ['Packing35.CrossExtensionReview.' + n for n in names]
    assert len({n for m in modules for n in m['declarations']}) == 63
    raw = (ROOT / 'bridge-observations/47267141299/recovered/research-helper-receipt.json').read_bytes()
    prior_hash = 'dcaa3b3f00c8f857024f5ffb629d0f655a531e8069c390057a11f294cc3e89f8'
    assert meta(raw)['sha256'] == prior_hash
    prior = json.loads(raw)
    assert prior['helper_check_passed'] is True
    assert prior['evidence_commit'] == 'a78be2d1a88df4fb667b658f2b2dcf30b2e5360e'
    assert prior['module_count'] == 5 and prior['theorem_count'] == 54
    integrity = json.loads((ROOT / 'bridge-observations/47267141299/artifact-integrity.json').read_bytes())
    assert integrity['integrity_passed'] is True and integrity['hosted_helper_check_passed'] is True
    assert integrity['raw_receipt_sha256'] == prior_hash
    ledger = {row['module']: row for row in prior['compile_ledger']['modules']}
    for module, old in zip(modules[:5], prior_modules):
        data = files[module['source']]
        assert data == (ROOT / 'hosted-lean-signed-gates-v2' / old['source']).read_bytes()
        assert len(data) == module['bytes']
        assert meta(data)['sha256'] == module['sha256'] == old['sha256'] == ledger[module['name']]['source_sha256']
        assert ledger[module['name']]['kernel_compile_success'] is True
    fresh = modules[-1]
    assert files[fresh['source']] == source_files['CrossExtension35Review.lean']
    assert meta(files[fresh['source']])['sha256'] == fresh['sha256'] == '8ce92f728f0490b3270d5b4fa446db7686e66ec9173254ef90dbadac727a33dc'
    assert len(files[fresh['source']]) == fresh['bytes'] == 6588
    assert files[fresh['source']].splitlines()[0] == b'import SignedGateAssembly35Review'
    source_manifest = json.loads(source_files['MANIFEST.json'])
    assert source_manifest['theorem_count'] == 9
    assert source_manifest['concrete_66_step_fold_implemented'] is False
    assert source_manifest['weighted_source_result_assumed'] is False
    workflow = '.github/workflows/c3333-cross-extension.yml'
    update = PREFIX + '/updates/cross-extension-v1'
    out, transport = ROOT / 'cross-extension-launch-v1', ROOT / 'cross-extension-transport-v1'
    assert not out.exists() and not transport.exists(), 'Refusing to overwrite a frozen launch'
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
        add(update + '/source/' + name, data)
    for name in ['prepare_cross_extension_launch.py', 'prepare_bridge_update.py', 'prepare_completed_results.py',
                 'CROSS-EXTENSION-V1-CLOSING-REVIEW.json',
                 'CROSS-EXTENSION-PREPARATION-V1-SOURCE-REVIEW.json',
                 'CROSS-EXTENSION-PREPARATION-V1-SOURCE-REVIEW-CORRECTION.json',
                 'CROSS-EXTENSION-PREPARATION-V2-SOURCE-REVIEW.json',
                 'pr92-checkpoint-readback.json', 'weighted-v2-readback.json', 'prefix-v3-readback.json',
                 'published-artifact-duplicate-cleanup-post-pr92.json']:
        add(update + '/' + name, (ROOT / name).read_bytes())
    status = {'recorded_at': datetime.now(timezone.utc).isoformat(), 'parent_expected': args.parent,
              'kind': 'bounded_constructive_fresh_variable_extension_request', 'packet': packet,
              'packet_manifest_sha256': args.packet_manifest_sha256,
              'source_manifest_sha256': args.source_manifest_sha256,
              'required_modules': 6, 'required_reports': 63, 'retained_checked_reports': 54,
              'new_generic_extension_reports': 9, 'prior_successful_run': 47267141299,
              'prior_successful_receipt_sha256': prior_hash,
              'five_previously_successful_sources_unchanged': True,
              'new_hosted_result_observed': False, 'helper_check_passed': False,
              'weighted_result_assumed': False, 'concrete_66_step_fold_checked': False,
              'official_checked': False, 'full_root_accepted': False, 'publication_ready': False,
              'state_control_or_target_lease_changed': False,
              'interpretation': 'Nine generic fresh-output and earlier-variable preservation lemmas only. '
                                'The concrete 66-gate fold, support certificate, complete 903-clause extension, '
                                'physical interpretation, full kernel certificate and other budget orbits remain open.'}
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
             'required_modules': 6, 'required_reports': 63}
    (transport / 'index.json').write_bytes(encoded(index))
    (transport / 'readback-expected.json').write_bytes(encoded(expected))
    print(json.dumps({k: v for k, v in index.items() if k != 'text_chunks'}, indent=2))


if __name__ == '__main__':
    main()
