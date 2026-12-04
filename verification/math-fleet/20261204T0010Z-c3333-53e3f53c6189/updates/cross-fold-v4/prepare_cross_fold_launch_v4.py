#!/usr/bin/env python3
"""Freeze the concrete cross fold only after exact full Weighted V4 acceptance."""
import argparse
import json
import re
from datetime import datetime, timezone
from prepare_bridge_update import ROOT, PREFIX, frozen, meta, encoded


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--parent', required=True)
    parser.add_argument('--packet-manifest-sha256', required=True)
    parser.add_argument('--weighted-receipt-sha256', required=True)
    args = parser.parse_args()
    assert re.fullmatch(r'[0-9a-f]{40}', args.parent)
    assert all(re.fullmatch(r'[0-9a-f]{64}', value) for value in
               [args.packet_manifest_sha256, args.weighted_receipt_sha256])
    assert args.packet_manifest_sha256 == '6f881e884e792a94ee6d5676ac85c8548e6874cf6412b296e2a038cacbb7a52b'
    assert args.weighted_receipt_sha256 == 'a0580f91db746a7ad565638ca8f3b6253ae4de337e60ce6e0d6acac22ff9d346'
    packet, source = 'hosted-lean-cross-fold-v4', 'c3333-cross-fold-preparation-v3'
    source_hash = 'ff5be34ed0c468b71e2f4ff288312ddaa7fd85f8225354e029803d5065eb2219'
    files, source_files = frozen(packet, args.packet_manifest_sha256), frozen(source, source_hash)
    request = json.loads(files['helper-request.json'])
    weighted_request = json.loads((ROOT / 'hosted-lean-weighted-network-v4/helper-request.json').read_bytes())
    extension_request = json.loads((ROOT / 'hosted-lean-cross-extension-v1/helper-request.json').read_bytes())
    modules = request['modules']
    fold_names = ['fresh_gate_support', 'extendGate_sound', 'gate_truth_preserved',
                  'extendGates_invariant', 'freshSequence_take', 'cross_allocation_certificate',
                  'cross_prefix_invariant', 'cross_extend_old', 'cross_extend_gates',
                  'cross_extend_input', 'cross_units_of_value_three', 'cross_extend_exact_three',
                  'cross_auxiliary_extension']
    assert [module['name'] for module in modules] == [module['name'] for module in weighted_request['modules']] + [
        'CrossExtension35Review', 'CrossFold35Review']
    assert [len(module['declarations']) for module in modules] == [23, 7, 7, 6, 11, 11, 9, 13]
    assert len({name for module in modules for name in module['declarations']}) == 87
    assert modules[-1]['declarations'] == ['Packing35.CrossFoldReview.' + name for name in fold_names]
    assert request['pins'] == weighted_request['pins'] == extension_request['pins']

    def accepted_receipt(run, expected_sha, commit, module_count, report_count):
        directory = ROOT / 'bridge-observations' / str(run)
        raw = (directory / 'recovered/research-helper-receipt.json').read_bytes()
        assert meta(raw)['sha256'] == expected_sha
        receipt = json.loads(raw)
        recovery = json.loads((directory / 'recovered/receipt-readback.json').read_bytes())
        integrity = json.loads((directory / 'artifact-integrity.json').read_bytes())
        assert receipt['helper_check_passed'] is True and recovery['passed'] is True
        assert len(recovery['gates']) == 23 and all(recovery['gates'].values())
        assert not recovery['failed_gates']
        assert integrity['integrity_passed'] is True and integrity['hosted_helper_check_passed'] is True
        assert receipt['evidence_commit'] == recovery['commit'] == integrity['commit'] == commit
        assert recovery['run_id'] == integrity['run_id'] == run
        assert recovery['receipt_sha256'] == integrity['raw_receipt_sha256'] == expected_sha
        assert receipt['module_count'] == module_count and receipt['theorem_count'] == report_count
        assert integrity['audit_scope'] == 'all_modules' and integrity['axiom_report_count'] == report_count
        assert not integrity['failed_modules'] and not integrity['skipped_modules']
        assert all(row['kernel_compile_success'] for row in receipt['compile_ledger']['modules'])
        for key in ('official_checked', 'full_root_accepted', 'publication_ready'):
            assert receipt[key] is False and recovery[key] is False and integrity[key] is False
        return receipt

    # Missing, failed or partial Weighted evidence must block the builder before any output exists.
    weighted = accepted_receipt(47289533678, args.weighted_receipt_sha256,
                               'b2c408e5ef4042f0e3135652f20d542a3be5cf8b', 6, 65)
    extension_hash = '0857810388b084a3879ec94b2b61e658f60f88b6ade007af1abc717dd35c8b4d'
    extension = accepted_receipt(47280414298, extension_hash,
                                '52214d2cefa3302c0be5fc54730c542e04fd24a6', 6, 63)
    assert weighted['request_sha256'] == meta((ROOT / 'hosted-lean-weighted-network-v4/helper-request.json').read_bytes())['sha256']
    assert extension['request_sha256'] == meta((ROOT / 'hosted-lean-cross-extension-v1/helper-request.json').read_bytes())['sha256']
    weighted_ledger = {row['module']: row for row in weighted['compile_ledger']['modules']}
    extension_ledger = {row['module']: row for row in extension['compile_ledger']['modules']}
    assert weighted_ledger['WeightedNetwork35Review']['source_sha256'] == 'fa54ee2fdae0f1dd873ed71444dd7fd26ae4573cc3d3222b1b5fb96719f6e628'
    for module, old in zip(modules[:6], weighted_request['modules']):
        data = files[module['source']]
        assert data == (ROOT / 'hosted-lean-weighted-network-v4' / old['source']).read_bytes()
        assert len(data) == module['bytes'] and module['declarations'] == old['declarations']
        assert meta(data)['sha256'] == module['sha256'] == old['sha256'] == weighted_ledger[module['name']]['source_sha256']
    extension_module, old_extension = modules[6], extension_request['modules'][-1]
    data = files[extension_module['source']]
    assert data == (ROOT / 'hosted-lean-cross-extension-v1' / old_extension['source']).read_bytes()
    assert len(data) == extension_module['bytes'] and extension_module['declarations'] == old_extension['declarations']
    assert meta(data)['sha256'] == extension_module['sha256'] == extension_ledger['CrossExtension35Review']['source_sha256']
    assert meta(data)['sha256'] == '8ce92f728f0490b3270d5b4fa446db7686e66ec9173254ef90dbadac727a33dc'
    fold = modules[-1]
    assert files[fold['source']] == source_files['CrossFold35Review.lean']
    assert len(files[fold['source']]) == fold['bytes'] == 11003
    assert meta(files[fold['source']])['sha256'] == fold['sha256'] == '2522ef6ac67d3b6db7b626a0a0dd471ecf942150528f63aa2bad95c8f8f4f4ac'
    assert files[fold['source']].splitlines()[:2] == [b'import CrossExtension35Review', b'import WeightedNetwork35Review']
    failed_path = ROOT / 'bridge-observations/47292752305'
    failed_raw = (failed_path / 'recovered/research-helper-receipt.json').read_bytes()
    assert meta(failed_raw)['sha256'] == 'c10fd32f57ba285a99c855665376fa05bc5d4b838fd24b567752a67a79c58228'
    failed = json.loads(failed_raw)
    failed_integrity = json.loads((failed_path / 'artifact-integrity.json').read_bytes())
    assert failed['helper_check_passed'] is False and failed_integrity['integrity_passed'] is True
    assert failed['evidence_commit'] == failed_integrity['commit'] == 'b0bbf3bd23c0a8e0d0485228299dea688e3c013c'
    assert failed_integrity['raw_receipt_sha256'] == meta(failed_raw)['sha256']
    assert failed['module_count'] == 8 and failed['theorem_count'] == 87
    failed_module = failed['compile_ledger']['modules'][-1]
    assert failed_module['module'] == 'CrossFold35Review'
    assert failed_module['source_sha256'] == 'b39f734c8a527510a1dca690774eeda7292a20b357edabe24f6c5568f5cc8735'
    assert [error['pos']['line'] for error in failed_module['compiler_errors']] == [138, 138, 139, 140, 160]
    assert failed_module['exit_code'] == 1 and failed_module['stopped_for'] is None
    original = (ROOT / 'c3333-cross-fold-preparation-v1/CrossFold35Review.lean').read_text()
    before = '        rcases List.mem_cons.mp member with rfl | member\n        · exact gate_truth_preserved'
    after = '        rcases List.mem_cons.mp member with same | member\n        · subst other\n          exact gate_truth_preserved'
    before_bool = '          exact Bool.and_eq_true.mpr ⟨parts.1, ih (bound + 2) rest parts.2⟩'
    after_bool = '          rw [parts.1, ih (bound + 2) rest parts.2]'
    assert original.count(before) == original.count(before_bool) == 1
    v2_source = (ROOT / 'c3333-cross-fold-preparation-v2/CrossFold35Review.lean').read_bytes()
    assert original.replace(before, after).replace(before_bool, after_bool).encode() == v2_source
    assert meta(v2_source)['sha256'] == '203ac223a69f21ec7f6bb9ad732e4d1619be3b3f5cc74c1096ef7272fcb927b9'
    needle = b'          rw [parts.1, ih (bound + 2) rest parts.2]\n'
    assert v2_source.count(needle) == 1
    assert v2_source.replace(needle, needle + b'          rfl\n') == files[fold['source']]
    v3_obs = ROOT / 'bridge-observations/47295296843'
    v3_raw = (v3_obs / 'recovered/research-helper-receipt.json').read_bytes()
    assert meta(v3_raw)['sha256'] == '11982f86712043144233f8c4f24aa3870c2adb467b17ed488651f67244e1d0ac'
    v3 = json.loads(v3_raw)
    v3_i = json.loads((v3_obs / 'artifact-integrity.json').read_bytes())
    assert v3_i['integrity_passed'] and v3_i['raw_receipt_sha256'] == meta(v3_raw)['sha256']
    assert v3['evidence_commit'] == v3_i['commit'] == 'e9825e01f4ef448eedb895a9b91c0338109ba2bd'
    assert v3['helper_check_passed'] is False and v3['module_count'] == 8 and v3['theorem_count'] == 87
    m = v3['compile_ledger']['modules'][-1]
    assert m['source_sha256'] == meta(v2_source)['sha256'] and m['exit_code'] == 1 and m['stopped_for'] is None
    assert len(m['compiler_errors']) == 1 and '(true && true) = true' in m['compiler_errors'][0]['data']
    gate = request['weighted_v4_sealing_gate']
    assert gate['satisfied'] is True and gate['observed_receipt']['sha256'] == args.weighted_receipt_sha256
    assert gate['expected_run_id'] == 47289533678 and gate['expected_job_id'] == 144894318211
    assert gate['expected_evidence_commit'] == 'b2c408e5ef4042f0e3135652f20d542a3be5cf8b'
    assert gate['expected_weighted_source_sha256'] == weighted_ledger['WeightedNetwork35Review']['source_sha256']
    assert gate['expected_request_sha256'] == weighted['request_sha256']
    workflow = '.github/workflows/c3333-cross-fold.yml'
    update = PREFIX + '/updates/cross-fold-v4'
    out, transport = ROOT / 'cross-fold-launch-v4', ROOT / 'cross-fold-transport-v4'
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
    for name in ['prepare_cross_fold_launch_v4.py', 'prepare_bridge_update.py', 'prepare_completed_results.py',
                 'CROSS-FOLD-V4-CLOSING-REVIEW.json', 'CROSS-FOLD-V3-SOURCE-REVIEW.json',
                 'pr112-merge-readback.json', 'pr112-checkpoint-readback.json',
                 'weighted-v4-readback.json', 'weighted-v4-result-readback.json',
                 'WEIGHTED-NETWORK-V4-RESULT-ANALYSIS.json', 'CROSS-EXTENSION-V1-RESULT-ANALYSIS.json',
                 'CROSS-FOLD-V2-RESULT-ANALYSIS.json', 'cross-fold-v2-result-readback.json',
                 'pattern-symbolic-prefix-v1-result-readback.json', 'cross-fold-v3-result-readback.json',
                 'CROSS-FOLD-V3-RESULT-ANALYSIS.json', 'pr119-merge-readback.json', 'pr119-checkpoint-readback.json',
                 'canonical-publication-observation-20261204T0819Z.json']:
        add(update + '/' + name, (ROOT / name).read_bytes())
    status = {'recorded_at': datetime.now(timezone.utc).isoformat(), 'parent_expected': args.parent,
              'kind': 'concrete_cross_auxiliary_assignment_extension_request', 'packet': packet,
              'packet_manifest_sha256': args.packet_manifest_sha256, 'source_manifest_sha256': source_hash,
              'required_modules': 8, 'required_reports': 87, 'retained_checked_reports': 74,
              'new_concrete_fold_reports': 13, 'actual_weighted_success_run': 47289533678,
              'actual_weighted_success_receipt_sha256': args.weighted_receipt_sha256,
              'actual_generic_extension_success_run': 47280414298,
              'actual_generic_extension_success_receipt_sha256': extension_hash,
              'all_seven_previously_successful_sources_unchanged': True,
              'new_hosted_result_observed': False, 'helper_check_passed': False,
              'concrete_66_step_fold_checked': False,
              'official_checked': False, 'full_root_accepted': False, 'publication_ready': False,
              'state_control_or_target_lease_changed': False,
              'interpretation': 'The exact frozen 13-theorem source constructs the concrete 66-gate auxiliary assignment '
                                'and exact903-clause extension from inputsum3. All87 reports are required. '
                                'This request does not establish the remaining20 networks, all physical meanings, '
                                'complete kernel certificate, other budget orbits or full A214294 target.'}
    add(update + '/STATUS.json', encoded(status))
    manifest_path = update + '/MANIFEST.json'
    add(manifest_path, encoded({'parent_expected': args.parent,
        'files': [{'path': name, **meta(data)} for name, data in sorted(payload.items())],
        'self_excluded': manifest_path, 'intended_all_paths_new': False,
        'workflow_replacement_only': workflow, 'all_nonworkflow_paths_new': True,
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
    for index, start in enumerate(range(0, len(serialized), 500000)):
        name = f'tree-text-{index:03d}.jsonpart'
        (transport / name).write_text(serialized[start:start + 500000])
        chunks.append(name)
    index = {'parent_expected': args.parent, 'entries': len(entries), 'text_entries': len(entries),
             'text_chunks': chunks, 'blobs': [], 'bytes': sum(row['bytes'] for row in expected),
             'manifest_sha256': meta(payload[manifest_path])['sha256'],
             'packet_manifest_sha256': args.packet_manifest_sha256,
             'workflow_added': None, 'workflow_replacement_only': workflow,
             'intended_all_paths_new': False, 'all_nonworkflow_paths_new': True,
             'required_modules': 8, 'required_reports': 87}
    (transport / 'index.json').write_bytes(encoded(index))
    (transport / 'readback-expected.json').write_bytes(encoded(expected))
    print(json.dumps({key: value for key, value in index.items() if key != 'text_chunks'}, indent=2))


if __name__ == '__main__':
    main()
