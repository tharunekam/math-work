#!/usr/bin/env python3
"""Freeze a concrete weighted-network request from five genuinely checked sources."""
import argparse
import json
import re
from datetime import datetime, timezone
from prepare_bridge_update import ROOT, PREFIX, frozen, meta, encoded


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--parent', required=True)
    p.add_argument('--version', type=int, choices=[1, 2, 3, 4], default=1)
    p.add_argument('--packet-manifest-sha256', required=True)
    p.add_argument('--source-manifest-sha256', required=True)
    a = p.parse_args()
    assert re.fullmatch(r'[0-9a-f]{40}', a.parent)
    for value in (a.packet_manifest_sha256, a.source_manifest_sha256):
        assert re.fullmatch(r'[0-9a-f]{64}', value)
    packet = f'hosted-lean-weighted-network-v{a.version}'
    source = 'c3333-weighted-network-review' if a.version == 1 else f'c3333-weighted-network-review-v{a.version}'
    files = frozen(packet, a.packet_manifest_sha256)
    source_files = frozen(source, a.source_manifest_sha256)
    request = json.loads(files['helper-request.json'])
    prior_request = json.loads((ROOT / 'hosted-lean-signed-gates-v2/helper-request.json').read_bytes())
    old_modules = prior_request['modules']
    assert len(old_modules) == 5
    modules = request['modules']
    assert [m['name'] for m in modules] == [m['name'] for m in old_modules] + ['WeightedNetwork35Review']
    assert [len(m['declarations']) for m in modules] == [23, 7, 7, 6, 11, 11]
    assert request['pins'] == prior_request['pins']
    old_names = [n for m in old_modules for n in m['declarations']]
    new_names = [n for m in modules for n in m['declarations']]
    assert len(old_names) == len(set(old_names)) == 54
    assert len(new_names) == len(set(new_names)) == 65
    assert new_names[:54] == old_names
    suffix = 'Packing35.WeightedNetworkReview.'
    assert new_names[54:] == [suffix + n for n in [
        *[f'cross_level_{i}_conservation' for i in range(6)],
        'cross_gates_conservation', 'cross_formula_eq', 'cross_units_iff',
        'cross_units_value', 'cross_exact_three']]
    prior_raw = (ROOT / 'bridge-observations/47267141299/recovered/research-helper-receipt.json').read_bytes()
    prior_hash = 'dcaa3b3f00c8f857024f5ffb629d0f655a531e8069c390057a11f294cc3e89f8'
    assert meta(prior_raw)['sha256'] == prior_hash
    prior = json.loads(prior_raw)
    assert prior['helper_check_passed'] is True
    assert prior['evidence_commit'] == 'a78be2d1a88df4fb667b658f2b2dcf30b2e5360e'
    assert prior['module_count'] == 5 and prior['theorem_count'] == 54
    integrity = json.loads((ROOT / 'bridge-observations/47267141299/artifact-integrity.json').read_bytes())
    assert integrity['integrity_passed'] is True and integrity['hosted_helper_check_passed'] is True
    assert integrity['raw_receipt_sha256'] == prior_hash
    ledger = {r['module']: r for r in prior['compile_ledger']['modules']}
    for m, old in zip(modules[:5], old_modules):
        data = files[m['source']]
        assert ledger[m['name']]['kernel_compile_success'] is True
        assert meta(data)['sha256'] == m['sha256'] == old['sha256'] == ledger[m['name']]['source_sha256']
        assert len(data) == m['bytes'] and m['declarations'] == old['declarations']
        assert data == (ROOT / 'hosted-lean-signed-gates-v2' / old['source']).read_bytes()
    fresh = modules[-1]
    assert files[fresh['source']] == source_files['WeightedNetwork35Review.lean']
    assert meta(files[fresh['source']])['sha256'] == fresh['sha256']
    assert len(files[fresh['source']]) == fresh['bytes']
    if a.version == 2:
        failed_raw = (ROOT / 'bridge-observations/47276293475/recovered/research-helper-receipt.json').read_bytes()
        assert meta(failed_raw)['sha256'] == '113815e1f53cf1d13b117bfdf95d81ba2cf6f0eabb4e3a15c474e3900f142258'
        failed = json.loads(failed_raw)
        assert failed['helper_check_passed'] is False
        assert failed['evidence_commit'] == 'f1880e92b3cf549c1e68fd2dd20cb25f9625646b'
        assert failed['module_count'] == 6 and failed['theorem_count'] == 65
        failed_integrity = json.loads((ROOT / 'bridge-observations/47276293475/artifact-integrity.json').read_bytes())
        assert failed_integrity['integrity_passed'] is True
        assert failed_integrity['raw_receipt_sha256'] == meta(failed_raw)['sha256']
        old_source = (ROOT / 'c3333-weighted-network-review/WeightedNetwork35Review.lean').read_bytes()
        assert meta(old_source)['sha256'] == '1a982713e93bfbea1cc9c3f2bbd619759c762cef4119a81439dffbd8512736bd'
        assert old_source.count(b'(variable : ') == old_source.count(b'(variable, true)') == 1
        repaired = old_source.replace(b'(variable : ', b'(idx : ').replace(b'(variable, true)', b'(idx, true)')
        assert files[fresh['source']] == repaired
        old_weighted = json.loads((ROOT / 'hosted-lean-weighted-network-v1/helper-request.json').read_bytes())
        assert [m['declarations'] for m in modules] == [m['declarations'] for m in old_weighted['modules']]
    elif a.version >= 3:
        failed_raw = (ROOT / 'bridge-observations/47278861761/recovered/research-helper-receipt.json').read_bytes()
        assert meta(failed_raw)['sha256'] == 'd2fa6a3c7d1eac358769735961eafaa38e14350ce306a7ec28f9d460d09f32aa'
        failed = json.loads(failed_raw)
        assert failed['helper_check_passed'] is False
        assert failed['evidence_commit'] == '59aef16cf812f8cc2c9683643b30ae83f4a2c7fe'
        assert failed['module_count'] == 6 and failed['theorem_count'] == 65
        failed_integrity = json.loads((ROOT / 'bridge-observations/47278861761/artifact-integrity.json').read_bytes())
        assert failed_integrity['integrity_passed'] is True
        assert failed_integrity['raw_receipt_sha256'] == meta(failed_raw)['sha256']
        diagnostic_raw = (ROOT / 'bridge-observations/47282660429/recovered/research-helper-receipt.json').read_bytes()
        assert meta(diagnostic_raw)['sha256'] == '8919536693dea356ef3fa91813c0ff5f707b0515dbc7ba4f5bf88e67f1ebc858'
        diagnostic = json.loads(diagnostic_raw)
        assert diagnostic['helper_check_passed'] is False
        assert diagnostic['evidence_commit'] == '197ebe635f698d036ed585f5a290cb0df6af26c0'
        assert diagnostic['module_count'] == 8 and diagnostic['theorem_count'] == 70
        diag_ledger = diagnostic['compile_ledger']['modules']
        assert all(row['kernel_compile_success'] for row in diag_ledger[:7])
        assert diag_ledger[-1]['module'] == 'WeightedNetwork35ReviewPrefixC'
        assert diag_ledger[-1]['stopped_for'] == 'module_timeout'
        diagnostic_integrity = json.loads((ROOT / 'bridge-observations/47282660429/artifact-integrity.json').read_bytes())
        assert diagnostic_integrity['integrity_passed'] is True
        assert diagnostic_integrity['raw_receipt_sha256'] == meta(diagnostic_raw)['sha256']
        old_source = (ROOT / 'c3333-weighted-network-review-v2/WeightedNetwork35Review.lean').read_bytes()
        assert meta(old_source)['sha256'] == 'cf4a0b0131c9ea901aa1dcdf904474d6ace0f697153ce33a966435bf0c1e7730'
        statement = b'theorem cross_formula_eq :\n    crossFormula = assemble crossGates ++ crossUnits := by\n'
        next_statement = b'\ntheorem cross_units_iff'
        def split_body(data):
            assert data.count(statement) == data.count(next_statement) == 1
            prefix, rest = data.split(statement)
            body, suffix_bytes = rest.split(next_statement)
            return prefix + statement, body, next_statement + suffix_bytes
        before, after = split_body(old_source), split_body(files[fresh['source']])
        assert before[0] == after[0] and before[2] == after[2]
        assert before[1] != after[1]
        old_weighted = json.loads((ROOT / 'hosted-lean-weighted-network-v2/helper-request.json').read_bytes())
        assert [m['declarations'] for m in modules] == [m['declarations'] for m in old_weighted['modules']]
        if a.version == 4:
            latest_failed_raw = (ROOT / 'bridge-observations/47286988679/recovered/research-helper-receipt.json').read_bytes()
            assert meta(latest_failed_raw)['sha256'] == '991cd79a99f119dad2b695eb5d03c6aa58ce6407621841e5daf94b500eb18400'
            latest_failed = json.loads(latest_failed_raw)
            assert latest_failed['helper_check_passed'] is False
            assert latest_failed['evidence_commit'] == '14c3bb0c2165e2e320a59a52ae65af3c6d85ffa4'
            assert latest_failed['module_count'] == 6 and latest_failed['theorem_count'] == 65
            latest_row = latest_failed['compile_ledger']['modules'][-1]
            assert latest_row['module'] == 'WeightedNetwork35Review' and latest_row['exit_code'] == 1
            assert len(latest_row['compiler_errors']) == 1
            assert latest_row['compiler_errors'][0]['pos'] == {'line': 1416, 'column': 43}
            assert latest_row['cgroup_memory_events_before'] == latest_row['cgroup_memory_events_after']
            latest_integrity = json.loads((ROOT / 'bridge-observations/47286988679/artifact-integrity.json').read_bytes())
            assert latest_integrity['integrity_passed'] is True
            assert latest_integrity['raw_receipt_sha256'] == meta(latest_failed_raw)['sha256']
            v3_source = (ROOT / 'c3333-weighted-network-review-v3/WeightedNetwork35Review.lean').read_bytes()
            assert meta(v3_source)['sha256'] == '2a0935acf91684858fbb2c325afa2757e48f5cb6b46ba7703b916281ef6cf1e9'
            old_block = (b'    simp only [crossGates, crossLevel0, crossLevel1, crossLevel2, crossLevel3,\n'
                         b'      crossLevel4, crossLevel5, List.foldr, Gate.formula, halfInstance, fullInstance,\n'
                         b'      substituteCNF, Array.toList_map] <;> rfl\n')
            assert v3_source.count(old_block) == 1
            prefix_bytes, suffix_bytes = v3_source.split(old_block)
            current = files[fresh['source']]
            assert current.startswith(prefix_bytes) and current.endswith(suffix_bytes)
            assert current != v3_source
    workflow = '.github/workflows/c3333-weighted-network.yml'
    update = PREFIX + f'/updates/weighted-network-v{a.version}'
    out, transport = ROOT / f'weighted-network-launch-v{a.version}', ROOT / f'weighted-network-transport-v{a.version}'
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
    for name in ['prepare_weighted_network_launch.py', 'prepare_bridge_update.py', 'prepare_completed_results.py',
                 f'WEIGHTED-NETWORK-V{a.version}-CLOSING-REVIEW.json',
                 'combined-results-readback.json', 'bridge-v6-readback.json']:
        add(update + '/' + name, (ROOT / name).read_bytes())
    if a.version == 2:
        for name in ['dual-results-v6-weighted-v1-readback.json', 'pr92-merge-readback.json',
                     'pr92-checkpoint-readback.json', 'WEIGHTED-NETWORK-V1-RESULT-ANALYSIS.json']:
            add(update + '/' + name, (ROOT / name).read_bytes())
    if a.version >= 3:
        for name in ['pr108-merge-readback.json', 'pr108-checkpoint-readback.json',
                     'triple-results-weighted2-prefix3-cross1-readback.json',
                     'weighted-prefix-v1-readback.json', 'weighted-prefix-v1-result-readback.json',
                     'WEIGHTED-NETWORK-V2-RESULT-ANALYSIS.json',
                     'WEIGHTED-PREFIX-V1-RESULT-ANALYSIS.json', 'WEIGHTED-NETWORK-V3-SOURCE-REVIEW.json']:
            add(update + '/' + name, (ROOT / name).read_bytes())
    if a.version == 4:
        for name in ['weighted-v3-readback.json', 'weighted-v3-result-readback.json',
                     'WEIGHTED-NETWORK-V3-RESULT-ANALYSIS.json',
                     'WEIGHTED-NETWORK-V4-SOURCE-REVIEW.json', 'bridge-v7-readback.json']:
            add(update + '/' + name, (ROOT / name).read_bytes())
    status = {
        'recorded_at': datetime.now(timezone.utc).isoformat(), 'parent_expected': a.parent,
        'kind': 'concrete_cross_counter_network_soundness_request', 'packet': packet,
        'packet_manifest_sha256': a.packet_manifest_sha256,
        'source_manifest_sha256': a.source_manifest_sha256,
        'required_modules': 6, 'required_reports': 65, 'retained_checked_reports': 54,
        'new_explicit_network_reports': 11, 'prior_successful_run': 47267141299,
        'prior_successful_receipt_sha256': prior_hash,
        'five_previously_successful_sources_unchanged': True,
        'reserved_keyword_binder_repair_only': a.version == 2,
        'all_eleven_network_theorem_statements_and_bodies_unchanged': a.version == 2,
        'new_hosted_result_observed': False, 'helper_check_passed': False,
        'official_checked': False, 'full_root_accepted': False, 'publication_ready': False,
        'state_control_or_target_lease_changed': False,
        'interpretation': 'A new concrete proof for the exact 66-gate, 903-clause cross-hole '
                          'counter block, requiring all eleven explicit network reports. '
                          'The other twenty networks, constructive auxiliary extension, '
                          'physical boundary meanings and full A214294 target remain open.'}
    if a.version >= 3:
        status.update({
            'cross_formula_eq_body_only_repair': True,
            'all_eleven_statements_and_other_ten_bodies_unchanged': True,
            'all_public_definitions_literal_data_imports_reports_and_options_unchanged': True,
            'prior_full_failure_run': 47278861761,
            'prior_full_failure_receipt_sha256': meta(failed_raw)['sha256'],
            'prior_diagnostic_run': 47282660429,
            'prior_diagnostic_receipt_sha256': meta(diagnostic_raw)['sha256'],
            'diagnostic_prefix_a_and_b_compiled': True,
            'diagnostic_prefix_c_timed_out': True,
            'exact_internal_failure_command_inferred': False,
            'performance_improvement_observed': False})
    if a.version == 4:
        status.update({
            'staged_normalization_block_only_repair_relative_to_v3': True,
            'previous_v3_full_failure_run': 47286988679,
            'previous_v3_full_failure_receipt_sha256': meta(latest_failed_raw)['sha256'],
            'previous_v3_failure_kind': 'single rfl compiler error at line1416, with no memory event',
            'local_append_and_assemble_row_lemmas_unchanged_from_v3': True})
    add(update + '/STATUS.json', encoded(status))
    manifest_path = update + '/MANIFEST.json'
    add(manifest_path, encoded({'parent_expected': a.parent,
        'files': [{'path': n, **meta(d)} for n,d in sorted(payload.items())],
        'self_excluded': manifest_path, 'intended_all_paths_new': a.version == 1,
        'workflow_replacement_only': workflow if a.version >= 2 else None,
        'all_nonworkflow_paths_new': True,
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
             'workflow_added': workflow if a.version == 1 else None,
             'workflow_replacement_only': workflow if a.version >= 2 else None,
             'intended_all_paths_new': a.version == 1, 'all_nonworkflow_paths_new': True,
             'required_modules': 6, 'required_reports': 65}
    (transport / 'index.json').write_bytes(encoded(index))
    (transport / 'readback-expected.json').write_bytes(encoded(expected))
    print(json.dumps({k:v for k,v in index.items() if k != 'text_chunks'}, indent=2))


if __name__ == '__main__':
    main()
