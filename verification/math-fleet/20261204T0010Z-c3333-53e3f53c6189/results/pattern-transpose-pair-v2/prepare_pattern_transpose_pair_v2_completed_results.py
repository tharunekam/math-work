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


PACKET = 'hosted-lean-pattern-transpose-pair-v2'
WORKFLOW = '.github/workflows/c3333-pattern-prefix.yml'
SLICE_INVENTORY = [('PatternTransposePairSliceReview',
                    'f5f1747b8314eef11d0ef964c3895b0656c3154ac4679f22ef944e87f38ecea1',
                    ['Packing35.PatternTransposePairSliceReview.pattern_transpose'])]
PRIOR = [('hosted-lean-pattern-symbolic-prefix-v2', 47296906916,
          'bb287f39c9347eebc77febb8d43ddbe2cc3eb8dd',
          'dddecee91dfdaa2a8e97f8655f7be8aeb190f5fe220df9021296332aa161a7af',
          '85e89f5beca290e2ab38719cbf760bb4dea4deaadb9639fa1c97b3d1a12dd327', 3, 68)]


def accepted_modules(packet, run_id, head, receipt_hash, integrity_hash, count, reports):
    obs = ROOT / 'bridge-observations' / str(run_id)
    raw = (obs / 'recovered/research-helper-receipt.json').read_bytes()
    integrity_raw = (obs / 'artifact-integrity.json').read_bytes()
    assert meta(raw)['sha256'] == receipt_hash and meta(integrity_raw)['sha256'] == integrity_hash
    accepted = json.loads(raw)
    integrity = json.loads(integrity_raw)
    assert integrity['run_id'] == run_id and integrity['commit'] == accepted['evidence_commit'] == head
    assert integrity['integrity_passed'] and integrity['raw_receipt_sha256'] == receipt_hash
    assert accepted['helper_check_passed'] and accepted['diagnostic_audit_scope'] == 'all_modules'
    request_bytes = (ROOT / packet / 'helper-request.json').read_bytes()
    assert accepted['request_sha256'] == meta(request_bytes)['sha256']
    modules = json.loads(request_bytes)['modules']
    names = [n for module in modules for n in module['declarations']]
    assert len(modules) == count and len(names) == len(set(names)) == reports
    assert names == accepted['compile_ledger']['audit_theorem_names']
    assert set(names) == set(accepted['axioms'])
    assert {m['name']: m['sha256'] for m in modules} == accepted['source_sha256']
    return [(m['name'], m['sha256'], m['declarations']) for m in modules]


def exact_profile(request):
    expected = accepted_modules(*PRIOR[0])
    expected.extend(SLICE_INVENTORY)
    assert request['diagnostic_only'] is True and request['new_mathematical_credit'] == 0
    assert request['full_pattern_module_checked'] is False
    assert (request['full_pattern_reports_still_required'], request['full_bridge_reports_still_required']) == (26, 191)
    source = ROOT / 'c3333-pattern-adjacent-pair-fallback-v2'
    assert meta((source / 'MANIFEST.json').read_bytes())['sha256'] == 'f90a64ab678d01dcdf386bc22b009de895af463a956b220273f0d56e3ce9d2dc'
    assert (ROOT / PACKET / 'derived/PatternTransposePairSliceReview.lean').read_bytes() == (source / 'PatternTransposePairSliceReview.lean').read_bytes()
    failed = ROOT / 'bridge-observations/47302215644'
    raw = (failed / 'recovered/research-helper-receipt.json').read_bytes()
    integrity = (failed / 'artifact-integrity.json').read_bytes()
    assert meta(raw)['sha256'] == 'e16ecfd16baf971ff6be564b061090f28a96af1d1d3b64d1ea0cd2ce00b20bf4'
    assert meta(integrity)['sha256'] == 'b4a4fd373f1f469cc358e0033589bf57c6986fb8c80dea035d5dfbff47b2fd43'
    previous = json.loads(raw)
    assert previous['helper_check_passed'] is False and previous['observed_axiom_report_count'] == 72
    assert previous['diagnostic_failed_modules'] == ['PatternTransposeSliceReview']
    previous_pair = ROOT / 'bridge-observations/47304422226'
    raw_pair = (previous_pair / 'recovered/research-helper-receipt.json').read_bytes()
    integrity_pair = (previous_pair / 'artifact-integrity.json').read_bytes()
    assert meta(raw_pair)['sha256'] == request['previous_pair_failure']['receipt_sha256'] == '150f0eca823be8cdcaaad63715fe1977eff8cd5dfd4098a536863d20e436aae6'
    assert meta(integrity_pair)['sha256'] == request['previous_pair_failure']['artifact_integrity_sha256'] == '160cb0854d529dcc8424a71eef2b724fb4796a991e2b7c420dee2b259337a5df'
    failed_pair, verified_pair = json.loads(raw_pair), json.loads(integrity_pair)
    assert verified_pair['integrity_passed'] and verified_pair['raw_receipt_sha256'] == meta(raw_pair)['sha256']
    assert failed_pair['helper_check_passed'] is False and failed_pair['observed_axiom_report_count'] == 68
    assert failed_pair['diagnostic_failed_modules'] == ['PatternTransposePairSliceReview']
    assert failed_pair['compile_ledger']['modules'][-1]['compiler_errors'][0]['pos']['line'] == 62
    assert request['repair_source_manifest_sha256'] == 'f90a64ab678d01dcdf386bc22b009de895af463a956b220273f0d56e3ce9d2dc'
    assert [(m['name'], m['sha256'], m['declarations']) for m in request['modules']] == expected
    for module, digest, names in expected:
        assert meta((ROOT / PACKET / 'derived' / (module + '.lean')).read_bytes())['sha256'] == digest
    names = [name for _, _, reports in expected for name in reports]
    assert len(names) == len(set(names)) == 69
    return names


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--label', required=True)
    p.add_argument('--parent', required=True)
    p.add_argument('--run', required=True, type=int)
    p.add_argument('--packet', required=True)
    p.add_argument('--extra', action='append', default=[])
    p.add_argument('--folder', action='append', default=[])
    args = p.parse_args()
    if not __debug__:
        raise SystemExit('This archival verifier requires Python assertions enabled.')
    assert args.packet == PACKET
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
    names = exact_profile(request)
    expected_modules, expected_reports = 4, 69
    assert run['path'] == identity['workflow_path'] == WORKFLOW
    assert run['name'] == identity['workflow_name'] == 'C3333 Pattern prefix diagnostics'
    assert receipt['packet_kind'] == 'hosted_pattern_transpose_pair' and receipt['packet_revision'] == 2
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
        assert receipt['kernel_compile_success'] is True and receipt['axioms_allowed'] is True
        assert receipt['compile_ledger']['audit_theorem_names'] == names
        assert set(receipt['axioms']) == set(names)
        assert all(set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}
                   for axioms in receipt['axioms'].values())
        assert receipt['source_sha256'] == {m['name']: m['sha256'] for m in request['modules']}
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
                     'prepare_pattern_transpose_pair_v2_completed_results.py', 'bridge-v3-readback.json',
                     'V3-CLOSING-REVIEW.json']
    for name in default_files + args.extra:
        rel = PurePosixPath(name)
        assert not rel.is_absolute() and '..' not in rel.parts
        path = ROOT / name
        assert path.is_file() and not path.is_symlink()
        add(name, path.read_bytes())
    current_names = set(names)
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
        'official_checked_for_a214294': False, 'full_root_accepted': False,
        'publication_ready_for_a214294': False, 'state_control_or_target_lease_changed': False,
        'prior_worker_integration_pr': 76, 'integration_merge_asserted_by_local_assembly': False,
        'remaining_obligations': ['Full physical interpretation of the exact strengthened CNF',
                                 'Complete Lean kernel connection to the finite certificate',
                                 'The other 39 budget orbits'],
    }
    status.update({
        'kind': 'actual_completed_transpose_adjacent_pair_diagnostic',
        'dependency_run_id': PRIOR[0][1], 'dependency_receipt_sha256': PRIOR[0][3],
        'dependency_reports': 68, 'diagnostic_reports_required': 1,
        'diagnostic_only': True, 'new_mathematical_credit': 0,
        'full_pattern_module_checked': False, 'full_pattern_acceptance': False,
        'full_pattern_reports_still_required': 26, 'full_bridge_reports_still_required': 191,
        'previous_pair_diagnostic_failure_run': 47304422226,
        'previous_pair_failure_raw_sha256': '150f0eca823be8cdcaaad63715fe1977eff8cd5dfd4098a536863d20e436aae6',
        'previous_slice_failure_run_id': 47302215644,
        'previous_slice_failure_raw_sha256': 'e16ecfd16baf971ff6be564b061090f28a96af1d1d3b64d1ea0cd2ce00b20bf4',
    })
    add('STATUS.json', encode(status))
    coverage = (
        'This diagnostic includes the previously accepted L8 prerequisite and a single '
        'renamed transpose theorem. Its 69 required reports comprise 68 earlier reports '
        'and one repaired proof, which uses an adjacent-pair certificate. The result '
        'contributes no original-namespace Pattern or full 191-report bridge acceptance.\n\n')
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
