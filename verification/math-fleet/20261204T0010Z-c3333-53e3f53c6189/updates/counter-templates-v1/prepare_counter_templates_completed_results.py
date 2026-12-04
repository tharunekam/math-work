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


PACKET = 'hosted-lean-counter-templates-v1'
WORKFLOW = '.github/workflows/c3333-counter-templates.yml'
PRIOR = [
    ('hosted-lean-counter-ledger-v1', 47301375711,
     'b3fe9521e0a84d667dbd1a1d17510afb67c3a34c',
     '3ca475fd8b4861ff204548d709d4a60ca2e9b96a66f2ed5dc987ab0553eb4643',
     '6b589bb26179041219eff59d75283e43ed76eb1a31d5be5ca0d5981ff54d45e1', 6, 56),
]
NEW = [
    ('c3333-counter-template-instances-v1','ef6c8343504d9e94ea1ba17983152931a76c6e04f959a0c5b81e6c48e30771ec',
     'CounterTemplateInstances35Review','16499133494777b37f836b060c755758418cc3cf2de8f231e2d841f20c16589a',
     'Packing35.CounterTemplateInstancesReview',
     ['area_incidence','axis_incidence','occurrence_lengths','incidence_map',
      'area_substituted_conservation','axis_substituted_conservation']),
    ('c3333-counter-terminals-v1','7fe8a4ff2993c1a3c2ffd28d05fc8f366745c429620134b28b4578e03b38f05f',
     'CounterTerminals35Review','3ac1fd4516a1489047640c4daedaf5569bdafcc61a84054447516288e46589d2',
     'Packing35.CounterTerminalsReview',
     ['area_terminal_iff','area_substitution_iff','axis_terminal_iff','axis_substitution_iff']),
]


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
    for folder, manifest_hash, module, digest, namespace, shorts in NEW:
        original = ROOT / folder / (module + '.lean')
        assert meta((ROOT / folder / 'MANIFEST.json').read_bytes())['sha256'] == manifest_hash
        assert meta(original.read_bytes())['sha256'] == digest
        expected.append((module, digest, [namespace + '.' + n for n in shorts]))
    assert [(m['name'], m['sha256'], m['declarations']) for m in request['modules']] == expected
    for module, digest, names in expected:
        assert meta((ROOT / PACKET / 'derived' / (module + '.lean')).read_bytes())['sha256'] == digest
    names = [name for _, _, reports in expected for name in reports]
    assert len(names) == len(set(names)) == 66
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
    expected_modules, expected_reports = 8, 66
    expected_union_modules, expected_union_reports, expected_overlap = 15, 98, 37
    assert run['path'] == identity['workflow_path'] == WORKFLOW
    assert run['name'] == identity['workflow_name'] == 'C3333 counter template arithmetic'
    assert receipt['packet_kind'] == 'hosted_counter_templates' and receipt['packet_revision'] == 1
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
                     'prepare_counter_templates_completed_results.py', 'bridge-v3-readback.json',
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
    status.update({
        'kind': 'actual_completed_counter_template_arithmetic_helper',
        'accepted_dependencies': [{'run_id': row[1], 'head': row[2], 'receipt_sha256': row[3],
                                   'integrity_sha256': row[4]} for row in PRIOR],
        'distinct_previously_accepted_dependency_modules': 6,
        'distinct_previously_accepted_dependency_declarations': 56,
        'new_wiring_and_terminal_declarations_required': 10,
        'template_conservation_and_terminals_accepted': recovery['passed'],
        'concrete_saved_CNF_slots_checked_by_this_run': 0,
    })
    assert status['unique_modules_if_current_passed'] == expected_union_modules
    assert status['unique_theorems_if_current_passed'] == expected_union_reports
    assert status['overlapping_prior_theorems'] == expected_overlap
    add('STATUS.json', encode(status))
    coverage = (
        'The request comprises 56 previously accepted reports and ten new reports covering '
        'the two common wiring templates and their terminal predicates after substitution. '
        'The area predicate accepts residue one modulo five and the signed-axis predicate '
        'accepts the exact total 25. '
        f'The template request passed this run: **{str(recovery["passed"]).lower()}**. '
        'The 20 individual saved-CNF row and substitution bindings require a separate '
        'formal check. A successful result covers 98 distinct declarations across 15 modules '
        'when combined with the original 69-report check, with 37 declarations in common.\n\n')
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
