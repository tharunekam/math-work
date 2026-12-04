#!/usr/bin/env python3
"""Archive genuine completed hosted results and their review evidence."""
from pathlib import Path, PurePosixPath
from datetime import datetime, timezone
import argparse
import base64
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent
PREFIX = 'verification/math-fleet/20261204T0010Z-c3333-53e3f53c6189'


def meta(data):
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()}


def encode(obj):
    return (json.dumps(obj, indent=2, ensure_ascii=False) + '\n').encode()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--label', required=True)
    p.add_argument('--parent', required=True)
    p.add_argument('--run', required=True, type=int)
    p.add_argument('--packet', required=True)
    p.add_argument('--extra', action='append', default=[])
    p.add_argument('--folder', action='append', default=[])
    args = p.parse_args()
    assert re.fullmatch(r'[a-z0-9-]+', args.label)
    assert re.fullmatch(r'[0-9a-f]{40}', args.parent)
    obs = ROOT / 'bridge-observations' / str(args.run)
    raw = (obs / 'recovered/research-helper-receipt.json').read_bytes()
    receipt = json.loads(raw)
    recovery = json.loads((obs / 'recovered/receipt-readback.json').read_bytes())
    integrity = json.loads((obs / 'artifact-integrity.json').read_bytes())
    run = json.loads((obs / 'run.json').read_bytes())
    job = json.loads((obs / 'job.json').read_bytes())
    identity = json.loads((obs / 'expected-identity.json').read_bytes())
    artifacts = json.loads((obs / 'artifacts.json').read_bytes())['artifacts']
    request_bytes = (ROOT / args.packet / 'helper-request.json').read_bytes()
    request = json.loads(request_bytes)
    diagnostic_only = False
    diagnostic_weighted = False
    if re.fullmatch(r'hosted-lean-bridges-v[0-9]+', args.packet):
        if args.packet in ('hosted-lean-bridges-v6', 'hosted-lean-bridges-v7', 'hosted-lean-bridges-v8'):
            expected_modules, expected_reports = 12, 191
            expected_union_modules, expected_union_reports, expected_overlap = 16, 207, 53
            previous = json.loads((ROOT / 'hosted-lean-bridges-v5/helper-request.json').read_bytes())
            old_names = [n for m in previous['modules'] for n in m['declarations']]
            new_names = [n for m in request['modules'] for n in m['declarations']]
            assert [n for n in new_names if n in set(old_names)] == old_names
            assert len(old_names) == len(set(old_names)) == 189
            assert set(new_names) - set(old_names) == {
                'Packing35.PatternNormalizationReview.transposeRows_parity',
                'Packing35.PatternNormalizationReview.transposeRaw_parity'}
        else:
            expected_modules, expected_reports = 12, 189
            expected_union_modules, expected_union_reports, expected_overlap = 16, 205, 53
    elif args.packet in ('hosted-lean-pattern-symbolic-prefix-v1', 'hosted-lean-pattern-symbolic-prefix-v2'):
        diagnostic_only = True
        expected_union_modules = expected_union_reports = expected_overlap = None
        assert request['diagnostic_only'] is True
        assert request['full_pattern_module_checked'] is False
        diagnostic_letter = 'K' if args.packet.endswith('-v1') else 'L'
        diagnostic_names = ['PatternPrefix' + diagnostic_letter + 'Review']
        diagnostic_counts = [8]
        diagnostic_interpretation = (diagnostic_letter + ' checks the exact reviewed eight-statement prefix '
                                     'through transposeIndex_no_fixed, including the symbolic '
                                     'transposeRaw_parity repair and its three consumers.')
        full_pattern_reports = 26
        expected_modules, expected_reports = 3, 68
        assert [m['name'] for m in request['modules']] == ['Geometry35', 'PhysicalSymmetry35Review'] + diagnostic_names
        assert [len(m['declarations']) for m in request['modules']] == [23, 37, 8]
        suffixes = ['catalogRows_size', 'transposeRows_size', 'catalogIndex_bounded',
                    'transposeRows_parity', 'transposeRaw_parity', 'transposeRaw_bounded',
                    'transposeIndex_involutive', 'transposeIndex_no_fixed']
        assert request['modules'][-1]['declarations'] == ['Packing35.PatternPrefix' + diagnostic_letter + 'Review.' + n for n in suffixes]
    elif args.packet == 'hosted-lean-pattern-parity-v1':
        diagnostic_only = True
        expected_union_modules = expected_union_reports = expected_overlap = None
        assert request['diagnostic_only'] is True
        assert request['full_pattern_module_checked'] is False
        diagnostic_names = ['PatternPrefixIReview', 'PatternPrefixJReview']
        diagnostic_counts = [4, 4]
        diagnostic_interpretation = ('I checks the original V4 prefix through transposeRows_parity; '
                                     'J checks the V5 candidate through the same statement.')
        full_pattern_reports = 26
        expected_modules, expected_reports = 4, 68
        assert [m['name'] for m in request['modules']] == ['Geometry35', 'PhysicalSymmetry35Review'] + diagnostic_names
        assert [len(m['declarations']) for m in request['modules']] == [23, 37, 4, 4]
        suffixes = ['catalogRows_size', 'transposeRows_size', 'catalogIndex_bounded', 'transposeRows_parity']
        for letter, module in zip('IJ', request['modules'][2:]):
            assert module['declarations'] == ['Packing35.PatternPrefix' + letter + 'Review.' + n for n in suffixes]
    elif args.packet in ('hosted-lean-pattern-prefix-v1', 'hosted-lean-pattern-prefix-v2', 'hosted-lean-pattern-prefix-v3'):
        diagnostic_only = True
        expected_union_modules = expected_union_reports = expected_overlap = None
        assert request['diagnostic_only'] is True
        assert request['full_pattern_module_checked'] is False
        if args.packet.endswith('-v1'):
            diagnostic_names = ['PatternPrefixAReview', 'PatternPrefixBReview']
            diagnostic_counts = [2, 3]
            diagnostic_interpretation = 'A covers two size facts; B adds catalogIndex_bounded.'
        elif args.packet.endswith('-v2'):
            diagnostic_names = ['PatternPrefixCReview', 'PatternPrefixDReview', 'PatternPrefixEReview']
            diagnostic_counts = [4, 5, 9]
            diagnostic_interpretation = ('C ends at transposeRaw_bounded; D at transposeIndex_involutive; '
                                         'E at normalizeIndex_mem.')
        else:
            diagnostic_names = ['PatternPrefixFReview', 'PatternPrefixGReview', 'PatternPrefixHReview']
            diagnostic_counts = [8, 13, 17]
            diagnostic_interpretation = ('F ends at transposeIndex_no_fixed; G at pattern_bounds; '
                                         'H at representativeFlags_eq.')
        full_pattern_reports = 26 if args.packet.endswith('-v3') else 24
        expected_modules, expected_reports = 2 + len(diagnostic_names), 60 + sum(diagnostic_counts)
        assert [m['name'] for m in request['modules']] == [
            'Geometry35', 'PhysicalSymmetry35Review'] + diagnostic_names
        assert [len(m['declarations']) for m in request['modules']] == [23, 37] + diagnostic_counts
    elif args.packet == 'hosted-lean-weighted-prefix-v1':
        diagnostic_only = diagnostic_weighted = True
        expected_union_modules = expected_union_reports = expected_overlap = None
        assert request['diagnostic_only'] is True
        assert request['full_weighted_module_checked'] is False
        diagnostic_names = ['WeightedNetwork35ReviewPrefix' + c for c in 'ABC']
        diagnostic_counts = [1, 7, 8]
        diagnostic_interpretation = ('A ends at cross_level_0_conservation; B at cross_gates_conservation; '
                                     'C at cross_formula_eq.')
        expected_modules, expected_reports = 8, 70
        previous = json.loads((ROOT / 'hosted-lean-signed-gates-v2/helper-request.json').read_bytes())
        full = json.loads((ROOT / 'hosted-lean-weighted-network-v2/helper-request.json').read_bytes())
        assert [m['name'] for m in request['modules']] == [m['name'] for m in previous['modules']] + diagnostic_names
        assert [len(m['declarations']) for m in request['modules']] == [23, 7, 7, 6, 11, 1, 7, 8]
        assert [m['declarations'] for m in request['modules'][:5]] == [m['declarations'] for m in previous['modules']]
        for letter, count, module in zip('ABC', diagnostic_counts, request['modules'][5:]):
            assert module['declarations'] == [n.replace('Packing35.WeightedNetworkReview.',
                'Packing35.WeightedPrefix' + letter + 'Review.') for n in full['modules'][-1]['declarations'][:count]]
    elif args.packet in ('hosted-lean-cross-fold-v1', 'hosted-lean-cross-fold-v2', 'hosted-lean-cross-fold-v3', 'hosted-lean-cross-fold-v4'):
        expected_modules, expected_reports = 8, 87
        expected_union_modules, expected_union_reports, expected_overlap = 15, 119, 37
        weighted_version = 'v3' if args.packet.endswith('-v1') else 'v4'
        weighted = json.loads((ROOT / ('hosted-lean-weighted-network-' + weighted_version) / 'helper-request.json').read_bytes())
        extension = json.loads((ROOT / 'hosted-lean-cross-extension-v1/helper-request.json').read_bytes())
        assert [m['name'] for m in request['modules']] == [m['name'] for m in weighted['modules']] + [
            'CrossExtension35Review', 'CrossFold35Review']
        assert [len(m['declarations']) for m in request['modules']] == [23, 7, 7, 6, 11, 11, 9, 13]
        assert [m['declarations'] for m in request['modules'][:6]] == [m['declarations'] for m in weighted['modules']]
        assert request['modules'][6]['declarations'] == extension['modules'][-1]['declarations']
        assert request['modules'][-1]['declarations'] == ['Packing35.CrossFoldReview.' + n for n in [
            'fresh_gate_support', 'extendGate_sound', 'gate_truth_preserved',
            'extendGates_invariant', 'freshSequence_take', 'cross_allocation_certificate',
            'cross_prefix_invariant', 'cross_extend_old', 'cross_extend_gates',
            'cross_extend_input', 'cross_units_of_value_three', 'cross_extend_exact_three',
            'cross_auxiliary_extension']]
    elif args.packet == 'hosted-lean-q0-axis0-v1':
        expected_modules, expected_reports = 6, 64
        expected_union_modules, expected_union_reports, expected_overlap = 13, 96, 37
        old = json.loads((ROOT/'hosted-lean-signed-gates-v2/helper-request.json').read_bytes())
        source = json.loads((ROOT/'c3333-q0-axis0-soundness-v1/MANIFEST.json').read_bytes())
        assert [m['name'] for m in request['modules']] == [m['name'] for m in old['modules']] + ['Q0Axis0Soundness35Review']
        assert [len(m['declarations']) for m in request['modules']] == [23, 7, 7, 6, 11, 10]
        assert [m['declarations'] for m in request['modules'][:5]] == [m['declarations'] for m in old['modules']]
        assert request['modules'][-1]['declarations'] == source['all_theorems']
        assert request['modules'][-1]['sha256'] == '25ce456037d1ee206e68e861e4f8bafdb662c47d30ac3ce5e9c0725f143fe3e4'
    elif args.packet == 'hosted-lean-cross-extension-v1':
        expected_modules, expected_reports = 6, 63
        expected_union_modules, expected_union_reports, expected_overlap = 13, 95, 37
        assert [m['name'] for m in request['modules']] == [
            'Geometry35', 'Sinz35', 'Encoding35', 'CounterGates35Review',
            'SignedGateAssembly35Review', 'CrossExtension35Review']
        assert [len(m['declarations']) for m in request['modules']] == [23, 7, 7, 6, 11, 9]
        previous = json.loads((ROOT / 'hosted-lean-signed-gates-v2/helper-request.json').read_bytes())
        assert [m['declarations'] for m in request['modules'][:5]] == [m['declarations'] for m in previous['modules']]
        assert request['modules'][-1]['declarations'] == [
            'Packing35.CrossExtensionReview.' + n for n in [
                'positive_literal', 'writeFresh_sum', 'writeFresh_carry', 'writeFresh_old',
                'writeFresh_literal', 'writeFresh_formula', 'half_fresh_extension',
                'full_fresh_extension', 'seven_bits_three_iff']]
    elif args.packet in ('hosted-lean-weighted-network-v1', 'hosted-lean-weighted-network-v2', 'hosted-lean-weighted-network-v3', 'hosted-lean-weighted-network-v4'):
        expected_modules, expected_reports = 6, 65
        expected_union_modules, expected_union_reports, expected_overlap = 13, 97, 37
        assert [m['name'] for m in request['modules']] == [
            'Geometry35', 'Sinz35', 'Encoding35', 'CounterGates35Review',
            'SignedGateAssembly35Review', 'WeightedNetwork35Review']
        assert [len(m['declarations']) for m in request['modules']] == [23, 7, 7, 6, 11, 11]
        previous = json.loads((ROOT / 'hosted-lean-signed-gates-v2/helper-request.json').read_bytes())
        assert [m['declarations'] for m in request['modules'][:5]] == [m['declarations'] for m in previous['modules']]
        assert request['modules'][-1]['declarations'] == [
            'Packing35.WeightedNetworkReview.' + n for n in [
                *[f'cross_level_{i}_conservation' for i in range(6)],
                'cross_gates_conservation', 'cross_formula_eq', 'cross_units_iff',
                'cross_units_value', 'cross_exact_three']]
    else:
        assert re.fullmatch(r'hosted-lean-signed-gates-v[12]', args.packet)
        expected_modules, expected_reports = 5, 54
        expected_union_modules, expected_union_reports, expected_overlap = 12, 86, 37
        assert [m['name'] for m in request['modules']] == [
            'Geometry35', 'Sinz35', 'Encoding35', 'CounterGates35Review',
            'SignedGateAssembly35Review']
        assert [len(m['declarations']) for m in request['modules']] == [23, 7, 7, 6, 11]
    assert run['id'] == args.run and run['status'] == 'completed'
    assert recovery['run_id'] == integrity['run_id'] == identity['run_id'] == args.run
    assert job['run_id'] == args.run and job['status'] == 'completed'
    assert recovery['job_id'] == job['id'] == identity['job_id']
    assert job['head_sha'] == run['head_sha']
    assert run['run_attempt'] == job['run_attempt'] == identity['run_attempt']
    for key, data in {'logs': (obs / 'job.log').read_bytes(), 'request': request_bytes,
                      'run': (obs / 'run.json').read_bytes(), 'job': (obs / 'job.json').read_bytes(),
                      'identity': (obs / 'expected-identity.json').read_bytes()}.items():
        assert meta(data)['sha256'] == recovery['input_sha256'][key]
    assert receipt['evidence_commit'] == run['head_sha'] == recovery['commit'] == integrity['commit']
    assert integrity['integrity_passed'] is True
    assert integrity['raw_receipt_sha256'] == recovery['receipt_sha256'] == meta(raw)['sha256']
    assert len(artifacts) == 1
    artifact = artifacts[0]
    assert artifact['id'] == integrity['artifact_id']
    assert artifact['workflow_run']['id'] == args.run
    assert artifact['workflow_run']['head_sha'] == run['head_sha']
    assert artifact['workflow_run']['head_branch'] == run['head_branch']
    actual_zip = (obs / 'artifact.zip').read_bytes()
    assert len(actual_zip) == integrity['zip_bytes'] == artifact['size_in_bytes']
    assert meta(actual_zip)['sha256'] == integrity['zip_sha256']
    assert artifact['digest'] == 'sha256:' + integrity['zip_sha256']
    assert receipt['request_sha256'] == meta(request_bytes)['sha256']
    assert receipt['module_count'] == len(request['modules']) == expected_modules
    assert receipt['theorem_count'] == sum(len(x['declarations']) for x in request['modules']) == expected_reports
    assert receipt['helper_check_passed'] == recovery['passed'] == integrity['hosted_helper_check_passed']
    for key in ('official_checked', 'full_root_accepted', 'publication_ready'):
        assert receipt[key] is False and recovery[key] is False and integrity[key] is False
    if recovery['passed']:
        assert run['conclusion'] == 'success'
        assert integrity['audit_scope'] == 'all_modules'
        assert integrity['axiom_report_count'] == expected_reports
        assert not integrity['failed_modules'] and not integrity['skipped_modules']
    out = ROOT / ('result-update-' + args.label)
    transport = ROOT / ('result-transport-' + args.label)
    assert not out.exists() and not transport.exists()
    root_prefix = PREFIX + '/results/' + args.label
    payload = {}

    def add(relative, data):
        rel = PurePosixPath(relative)
        assert not rel.is_absolute() and '..' not in rel.parts
        name = root_prefix + '/' + relative
        assert name not in payload
        if not name.endswith(('.zip', '.gz')):
            text = data.decode('utf-8')
            assert not re.search(r'Automation_[0-9a-f]{32}|BEGIN_FOREGROUND_[A-Za-z0-9]|ghp_[A-Za-z0-9]{20,}', text)
        payload[name] = data

    def add_folder(folder):
        rel = PurePosixPath(folder)
        assert not rel.is_absolute() and '..' not in rel.parts
        path = ROOT / folder
        assert path.is_dir() and not path.is_symlink()
        for item in sorted(path.rglob('*')):
            if item.is_file() and '__pycache__' not in item.parts:
                assert not item.is_symlink()
                add(folder + '/' + str(item.relative_to(path)), item.read_bytes())

    add_folder('bridge-observations/' + str(args.run))
    for folder in args.folder:
        add_folder(folder)
    default_files = ['recover_hosted_receipt.py', 'verify_bridge_artifact.py',
                     'prepare_q0_completed_results.py', 'bridge-v3-readback.json',
                     'V3-CLOSING-REVIEW.json']
    for name in default_files + args.extra:
        rel = PurePosixPath(name)
        assert not rel.is_absolute() and '..' not in rel.parts
        path = ROOT / name
        assert path.is_file() and not path.is_symlink()
        add(name, path.read_bytes())
    original = json.loads((ROOT / 'hosted-lean-review-v4/helper-request.json').read_bytes())
    current_names = {n for m in request['modules'] for n in m['declarations']}
    original_names = {n for m in original['modules'] for n in m['declarations']}
    unique_modules = {m['name'] for m in request['modules']} | {m['name'] for m in original['modules']}
    status = {
        'recorded_at': datetime.now(timezone.utc).isoformat(), 'parent_expected': args.parent,
        'kind': 'actual_completed_conditional_bridge_result',
        'run_id': args.run, 'run_url': run['html_url'], 'checked_commit': run['head_sha'],
        'conclusion': run['conclusion'], 'helper_check_passed': recovery['passed'],
        'raw_receipt_sha256': meta(raw)['sha256'], 'artifact_sha256': integrity['zip_sha256'],
        'request_sha256': meta(request_bytes)['sha256'], 'packet': args.packet,
        'module_count': len(request['modules']), 'required_theorem_reports': len(current_names),
        'actual_theorem_reports': integrity['axiom_report_count'],
        'failed_modules': integrity['failed_modules'], 'skipped_modules': integrity['skipped_modules'],
        'audit_scope': integrity['audit_scope'],
        'prior_successful_helper_run': 47249685853, 'prior_helper_modules': len(original['modules']),
        'prior_helper_reports': len(original_names),
        'unique_modules_if_current_passed': len(unique_modules),
        'unique_theorems_if_current_passed': len(original_names | current_names),
        'overlapping_prior_theorems': len(original_names & current_names),
        'official_checked_for_a214294': False, 'full_root_accepted': False,
        'publication_ready_for_a214294': False, 'state_control_or_target_lease_changed': False,
        'prior_worker_integration_pr': 76, 'integration_merge_asserted_by_local_assembly': False,
        'remaining_obligations': ['Full physical interpretation of the exact strengthened CNF',
                                 'Complete Lean kernel connection to the finite certificate',
                                 'The other 39 budget orbits'],
    }
    if diagnostic_only:
        diagnostic_subject = 'Weighted' if diagnostic_weighted else 'Pattern'
        diagnostic_dependency_reports = 54 if diagnostic_weighted else 60
        diagnostic_full_reports = 11 if diagnostic_weighted else full_pattern_reports
        for key in ('unique_modules_if_current_passed', 'unique_theorems_if_current_passed',
                    'overlapping_prior_theorems'):
            del status[key]
        status.update({
            'kind': 'actual_completed_' + diagnostic_subject.lower() + '_prefix_diagnostic',
            'diagnostic_only': True, 'dependency_reports': diagnostic_dependency_reports,
            'diagnostic_reports': sum(diagnostic_counts),
            'full_' + diagnostic_subject.lower() + '_module_checked': False,
            'full_' + diagnostic_subject.lower() + '_acceptance': False,
            'mathematical_progress_increment_asserted': False,
            'interpretation': diagnostic_interpretation + ' '
                              'These diagnostic copies do not establish acceptance of the '
                              f'full {diagnostic_full_reports}-report {diagnostic_subject} module or add distinct research claims.'})
        if diagnostic_weighted:
            status['full_weighted_reports_still_required'] = 11
            status['full_weighted_request_reports_still_required'] = 65
    else:
        assert status['unique_modules_if_current_passed'] == expected_union_modules
        assert status['unique_theorems_if_current_passed'] == expected_union_reports
        assert status['overlapping_prior_theorems'] == expected_overlap
    add('STATUS.json', encode(status))
    coverage = (
        'This is a diagnostic-only check. ' + diagnostic_interpretation + ' '
        f'The {expected_reports} required reports comprise {diagnostic_dependency_reports} dependency reports and '
        f'{sum(diagnostic_counts)} reports from these copied prefixes. '
        'They do not add distinct mathematical claims and do not establish acceptance of the '
        f'full {diagnostic_full_reports}-report {diagnostic_subject} module.\n\n'
        if diagnostic_only else
        'The earlier successful ten-module check contains 69 reports. '
        f'When this {expected_modules}-module check passes all {expected_reports} reports, '
        f'the union with that original check covers {expected_union_modules} distinct modules '
        f'and {expected_union_reports} distinct declarations; {expected_overlap} reports overlap. '
        'This comparison does not assert that any other active or unsuccessful packet passed.\n\n')
    readme = ('# Actual completed hosted check\n\n'
              f'Hosted run [{args.run}]({run["html_url"]}) checked commit `{run["head_sha"]}`. '
              f'Its conclusion is **{run["conclusion"]}**; strict helper acceptance is **{str(recovery["passed"]).lower()}**. '
              f'The exact receipt records {integrity["axiom_report_count"]} axiom reports. '
              'The downloaded artifact, frozen request, complete compilation ledger, source hashes, successful compiler outputs and logs were independently matched.\n\n'
              + coverage +
              'These are conditional research helpers. The complete A214294 target is still open: physical interpretation of the strengthened CNF, the full kernel certificate connection and 39 other budget orbits remain. No A214294 official acceptance, publisher-ready marker or target lease is claimed.\n\n'
              'Original MO341854 and MO503885 submissions retain their existing publication intents and PRs. Included publication records are exact historical or freshly observed evidence, not an upstream merge assertion.\n')
    add('README.md', readme.encode())
    inventory = {'parent_expected': args.parent, 'root_prefix': root_prefix,
                 'files': [{'path':name, **meta(data)} for name,data in sorted(payload.items())],
                 'self_excluded': root_prefix + '/MANIFEST.json', 'remote_write_asserted': False}
    add('MANIFEST.json', encode(inventory))
    out.mkdir()
    transport.mkdir()
    entries, expected, blobs = [], [], []
    for name,data in sorted(payload.items()):
        path = out / name
        path.parent.mkdir(parents=True, exist_ok=True)
        if name.endswith('/bridge-observations/' + str(args.run) + '/artifact.zip'):
            # Keep the complete local payload without allocating a second copy
            # of the immutable, already verified downloaded artifact.
            path.hardlink_to(obs / 'artifact.zip')
            assert path.read_bytes() == data
        else:
            path.write_bytes(data)
        record = meta(data)
        expected.append({'path':name, 'mode':'100644', 'type':'blob', **record})
        if name.endswith(('.zip', '.gz')):
            b64 = base64.b64encode(data).decode('ascii')
            chunks = []
            for i,start in enumerate(range(0,len(b64),500000)):
                chunk_name = record['git_blob'] + f'-{i:03d}.base64'
                (transport / chunk_name).write_text(b64[start:start+500000])
                chunks.append(chunk_name)
            blobs.append({'path':name, **record, 'chunks':chunks})
        else:
            entries.append({'path':name, 'mode':'100644', 'type':'blob', 'content':data.decode('utf-8')})
    serialized = json.dumps(entries, ensure_ascii=False)
    text_chunks = []
    for i,start in enumerate(range(0,len(serialized),500000)):
        name = f'tree-text-{i:03d}.jsonpart'
        (transport/name).write_text(serialized[start:start+500000])
        text_chunks.append(name)
    index = {'parent_expected':args.parent, 'entries':len(expected), 'text_entries':len(entries),
             'text_chunks':text_chunks, 'blobs':blobs, 'bytes':sum(x['bytes'] for x in expected),
             'manifest_sha256':meta(payload[root_prefix+'/MANIFEST.json'])['sha256'],
             'root_prefix':root_prefix, 'intended_all_paths_new':True,
             'parent_path_absence_requires_remote_publication_preflight':True, 'workflows_changed':False}
    (transport/'readback-expected.json').write_bytes(encode(expected))
    (transport/'index.json').write_bytes(encode(index))
    print(json.dumps({k:v for k,v in index.items() if k not in ('blobs','text_chunks')},indent=2))


if __name__ == '__main__':
    main()
