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


PACKET = 'hosted-lean-bridges-v11'
WORKFLOW = '.github/workflows/c3333-independent-bridges.yml'
BASE = 'hosted-lean-bridges-v8'
SPLIT = 'c3333-pattern-modular-v1'
REPAIR = 'c3333-pattern-adjacent-pair-fallback-v2'
BASE_REQUEST = 'd10f85d8d8e19aa767d13bd934ff002ebda6efaaca9ad578780463bc70561c45'
BASE_RECEIPT = 'e230711061973c2e2da6a110687f53b4fb8adf89d335e0c1dbd120d1d242f6e4'
SPLIT_INVENTORY = '8a98f6cfa7a67e4effc19ef81e571a3c66bb62a75cc93d1461cafa3f6bd7ead2'
TRANSPOSE = 'PatternTranspose35Review'
FIXED = 'e42ae5471aa8913e1043741999cc1dc8366d488d3c26b3bff3a81d4f25de6778'
ORIGINAL_NS = 'Packing35.PatternNormalizationReview.'


def pinned(path, digest):
    data = path.read_bytes()
    assert meta(data)['sha256'] == digest, path
    return data


def verify_prerequisite(gate, is_pair):
    if is_pair:
        packet, run_id, job_id, head, count, reported = (
            'hosted-lean-pattern-transpose-pair-v2', 47306354704, 144950246919,
            'dea2cc7015520545337069462cb853ec38e24655', 69, 69)
        request_sha = '05abd0c701923cabd518d00aeeed08e054c880cbeff458f7e03f2351468539a8'
    else:
        packet, run_id, head, count, reported = (
            'hosted-lean-pattern-post12-v1', 47302215644,
            '321e000a60b88542c8bc4ea23539cc860f6d9756', 73, 72)
        request_sha = '29319ccee0c40e840d063a82602337c6de6bd60eaf2f8c9e8f471bd1f4a88e23'
    obs = ROOT / 'bridge-observations' / str(run_id)
    raw = pinned(obs / 'recovered/research-helper-receipt.json', gate['receipt_sha256'])
    recovery = json.loads(pinned(obs / 'recovered/receipt-readback.json', gate['recovery_sha256']))
    integrity = json.loads(pinned(obs / 'artifact-integrity.json', gate['artifact_integrity_sha256']))
    receipt = json.loads(raw)
    prior = json.loads(pinned(ROOT / packet / 'helper-request.json', request_sha))
    assert receipt['request_sha256'] == recovery['input_sha256']['request'] == request_sha
    assert gate['receipt_sha256'] == recovery['receipt_sha256'] == integrity['raw_receipt_sha256']
    assert gate['artifact_sha256'] == integrity['zip_sha256'] and integrity['integrity_passed']
    assert gate['run_id'] == recovery['run_id'] == integrity['run_id'] == run_id
    assert gate['evidence_commit'] == receipt['evidence_commit'] == recovery['commit'] == integrity['commit'] == head
    assert gate['job_id'] == recovery['job_id']
    assert receipt['helper_check_passed'] is is_pair and recovery['passed'] is is_pair
    assert integrity['hosted_helper_check_passed'] is is_pair
    assert gate['audit_scope'] == receipt['diagnostic_audit_scope'] == integrity['audit_scope']
    assert gate['required_reports'] == receipt['theorem_count'] == count
    assert gate['observed_reports'] == receipt['observed_axiom_report_count'] == integrity['axiom_report_count'] == reported
    assert integrity['request_driver_shell_match_frozen_packet'] and integrity['compile_ledger_exactly_matches']
    assert integrity['all_successful_olean_hashes_match'] and integrity['all_source_and_stdout_stderr_hashes_match']
    failing = [] if is_pair else ['PatternTransposeSliceReview']
    assert receipt['diagnostic_failed_modules'] == integrity['failed_modules'] == failing
    assert integrity['skipped_modules'] == []
    accepted_names = []
    for module, row in zip(prior['modules'], receipt['compile_ledger']['modules'], strict=True):
        assert row['module'] == module['name'] and row['source_sha256'] == module['sha256']
        if module['name'] not in failing:
            assert row['kernel_compile_success'] and row['exit_code'] == 0 and row['olean_sha256']
            accepted_names.extend(module['declarations'])
    assert accepted_names == receipt['compile_ledger']['audit_theorem_names']
    assert len(set(accepted_names)) == reported and set(accepted_names) == set(receipt['axioms'])
    assert all(set(a) <= {'propext','Classical.choice','Quot.sound'} for a in receipt['axioms'].values())
    if is_pair:
        assert gate['job_id'] == job_id and gate['audit_scope'] == 'all_modules'
        assert all(recovery['gates'].values()) and len(recovery['gates']) == 23
        assert receipt['kernel_compile_success'] and receipt['pinned_inputs_verified'] and receipt['axioms_allowed']
        assert receipt['compile_ledger']['all_modules_compiled'] and receipt['compile_ledger']['audit']['kernel_compile_success']
        for key, file in [('logs','job.log'), ('run','run.json'), ('job','job.json'), ('identity','expected-identity.json')]:
            pinned(obs/file, recovery['input_sha256'][key])
        assert json.loads((obs/'run.json').read_bytes())['conclusion'] == 'success'
        assert json.loads((obs/'job.json').read_bytes())['id'] == job_id
    else:
        assert gate['receipt_sha256'] == 'e16ecfd16baf971ff6be564b061090f28a96af1d1d3b64d1ea0cd2ce00b20bf4'
        assert gate['artifact_integrity_sha256'] == 'b4a4fd373f1f469cc358e0033589bf57c6986fb8c80dea035d5dfbff47b2fd43'
        assert gate['audit_scope'] == 'successful_modules_only'


def verify_prior_pair_failure(gate):
    run_id = 47304422226
    raw_sha = '150f0eca823be8cdcaaad63715fe1977eff8cd5dfd4098a536863d20e436aae6'
    integrity_sha = '160cb0854d529dcc8424a71eef2b724fb4796a991e2b7c420dee2b259337a5df'
    assert gate['receipt_sha256'] == raw_sha and gate['artifact_integrity_sha256'] == integrity_sha
    obs = ROOT / 'bridge-observations' / str(run_id)
    receipt = json.loads(pinned(obs / 'recovered/research-helper-receipt.json', raw_sha))
    integrity = json.loads(pinned(obs / 'artifact-integrity.json', integrity_sha))
    assert receipt['request_sha256'] == 'ce76769328c0037f93bf3fd50dd0a39d3f45243d4383697eb6d462ed7433d7c0'
    assert integrity['run_id'] == run_id and integrity['integrity_passed'] is True
    assert integrity['commit'] == receipt['evidence_commit'] == '92fe3b881d9dd82cc546dffa28920de1ab921823'
    assert gate['run_id'] == run_id and gate['job_id'] == 144943697456
    assert gate['evidence_commit'] == receipt['evidence_commit']
    assert gate['observed_reports'] == 68 and gate['required_reports'] == receipt['theorem_count'] == 69
    assert gate['audit_scope'] == receipt['diagnostic_audit_scope'] == 'successful_modules_only'
    assert integrity['raw_receipt_sha256'] == raw_sha and receipt['helper_check_passed'] is False
    assert receipt['diagnostic_failed_modules'] == ['PatternTransposePairSliceReview']
    assert receipt['observed_axiom_report_count'] == 68


def exact_profile(request):
    baseline = json.loads(pinned(ROOT/BASE/'helper-request.json', BASE_REQUEST))
    old = baseline['modules']
    modules = request['modules']
    assert request['packet_kind'] == 'hosted_lean_bridges' and request['packet_revision'] == 11
    assert request['pins'] == baseline['pins']
    assert request['previous_full_run'] == 47299524934 and request['previous_false_receipt_sha256'] == BASE_RECEIPT
    assert request['repaired_full_candidate_sha256'] == '8f147b0d4d837f4aff8799b794325ee59729f0a0352822edb9c6860d00dc506d'
    assert request['repaired_transpose_module_sha256'] == FIXED and request['all_191_report_names_retained']
    assert request['diagnostic_reports_added_to_full_inventory'] == 0
    assert len(modules) == 18 and len(old) == 12
    prefix, parts = modules[:11], modules[11:]
    actual_prior = json.loads(pinned(ROOT/'bridge-observations/47299524934/recovered/research-helper-receipt.json',BASE_RECEIPT))
    assert actual_prior['request_sha256'] == BASE_REQUEST and not actual_prior['helper_check_passed']
    assert len(actual_prior['axioms']) == 165 and actual_prior['diagnostic_failed_modules'] == ['PatternNormalization35Review']
    for mod, ori, row in zip(prefix,old[:-1],actual_prior['compile_ledger']['modules'][:-1],strict=True):
        assert (mod['name'],mod['sha256'],mod['declarations']) == (ori['name'],ori['sha256'],ori['declarations'])
        assert row['module'] == mod['name'] and row['source_sha256'] == mod['sha256'] and row['kernel_compile_success']
        assert pinned(ROOT/PACKET/mod['source'],mod['sha256']) == (ROOT/BASE/ori['source']).read_bytes()
    inventory = json.loads(pinned(ROOT/SPLIT/'inventory.json', SPLIT_INVENTORY))['modules']
    pinned(ROOT/REPAIR/'MANIFEST.json','f90a64ab678d01dcdf386bc22b009de895af463a956b220273f0d56e3ce9d2dc')
    pinned(ROOT/REPAIR/'PatternTransposePairSliceReview.lean','f5f1747b8314eef11d0ef964c3895b0656c3154ac4679f22ef944e87f38ecea1')
    fragment = pinned(ROOT/REPAIR/'adjacent.lean.fragment', 'ae92211850f1aa4852c13a0c6013c76eec9c9c4fee93e479b7c47171ac145f26')
    full = pinned(ROOT/REPAIR/'PatternNormalization35Review.lean',request['repaired_full_candidate_sha256'])
    namespace = b'namespace Packing35.PatternNormalizationReview\n'
    def namespace_body(text):
        return text.split(namespace,1)[1].split(b'#print axioms ',1)[0]
    combined = []
    for m, original in zip(parts,inventory,strict=True):
        name = original['module']
        assert m['name'] == name and m['declarations'] == [ORIGINAL_NS+n for n in original['reports']]
        assert m['imports'] == m['local_imports'] == original['imports']
        data = pinned(ROOT/SPLIT/'derived'/(name+'.lean'),original['sha256'])
        if name == TRANSPOSE:
            begin = data.index(b'theorem pattern_transpose :')
            end = data.index(b'#check pattern_transpose\n') + len(b'#check pattern_transpose\n')
            data = data[:begin] + fragment + data[end:]
            assert meta(data)['sha256'] == FIXED
        assert m['source'] == 'derived/'+name+'.lean' and pinned(ROOT/PACKET/m['source'],m['sha256']) == data
        combined.append(namespace_body(data))
    assert b''.join(combined) == namespace_body(full)
    assert [len(m['declarations']) for m in parts] == [8,4,2,1,1,2,8]
    names = [n for m in modules for n in m['declarations']]
    assert names == [n for m in old for n in m['declarations']] and len(names) == len(set(names)) == 191
    limits = request['resource_policy']
    assert limits['combined_pattern_cap_seconds'] == 900 and [limits['module_seconds'][m['name']] for m in parts] == [110,240,90,180,90,60,130]
    assert (limits['global_source_seconds'],limits['audit_reserve_seconds'],limits['global_seconds'],limits['memory'],limits['cpus']) == (1320,180,1500,'6g',2)
    verify_prior_pair_failure(request['previous_pair_v1_failure'])
    verify_prerequisite(request['previous_post12_sibling_evidence'],False)
    verify_prerequisite(request['successful_adjacent_pair_diagnostic'],True)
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
    expected_modules, expected_reports = 18, 191
    expected_union_modules, expected_union_reports, expected_overlap = 22, 207, 53
    assert run['path'] == identity['workflow_path'] == WORKFLOW
    assert run['name'] == identity['workflow_name'] == 'C3333 independent Lean bridges'
    assert receipt['packet_kind'] == 'hosted_lean_bridges' and receipt['packet_revision'] == 11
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
                     'prepare_repaired_modular_v11_completed_results.py', 'bridge-v3-readback.json',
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
        'kind': 'actual_completed_modular_conditional_bridge',
        'prior_eleven_module_run': 47299524934, 'prior_eleven_reports': 165,
        'accepted_post12_sibling_evidence': request['previous_post12_sibling_evidence'],
        'superseded_pair_failure': request['previous_pair_v1_failure'],
        'required_repaired_slice_evidence': request['successful_adjacent_pair_diagnostic'],
        'diagnostic_reports_added_to_full_inventory': 0,
        'original_namespace_pattern_modules': 7, 'required_pattern_reports': 26,
        'all_original_namespace_bridge_names_required': 191,
        'modular_conditional_helper_check_passed': recovery['passed'],
    })
    assert status['unique_modules_if_current_passed'] == expected_union_modules
    assert status['unique_theorems_if_current_passed'] == expected_union_reports
    assert status['overlapping_prior_theorems'] == expected_overlap
    add('STATUS.json', encode(status))
    coverage = (
        'The request contains the eleven previously checked sources, followed by seven '
        'original-namespace Pattern modules. It requires all 191 original declarations '
        'in their original audit order, including 26 Pattern declarations. The shared '
        'Pattern time allowance is 900 seconds. The separate diagnostic results are '
        'prerequisites and contribute zero original-namespace declarations. '
        f'The strict 18-module conditional helper check passed: **{str(recovery["passed"]).lower()}**. '
        'A successful result and the original ten-module 69-report check cover 207 distinct '
        'declarations across 22 modules, with 53 declarations in common.\n\n')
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
