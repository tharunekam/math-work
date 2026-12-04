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


PACKET = 'hosted-lean-bridges-v12'
WORKFLOW = '.github/workflows/c3333-independent-bridges.yml'
V11 = 'hosted-lean-bridges-v11'
V11_REQUEST = 'a094dcfce9fdb3bfb998506905d48c04247cde32db728c2899e30764b4bb5216'
V11_RUN = 47307224294
V11_JOB = 144953199047
V11_HEAD = '29087565e5cb657ac32f3ab6f10c68aea21af597'
V11_RECEIPT = 'de654b5e69df6bead5c979a0dbae24984c6cc3df2300f399a8534c3b8dedce69'
V11_RECOVERY = 'ffdb25df9a4a4842b14da7eb3a28abbf10e08683d44a1a901899280910df0d2e'
V11_INTEGRITY = 'd69ee636c1558759b8b10e973a45d24655f89c2c6044443b95d6016739afbcc3'
V11_LAST = 'c34642267daa882a9d264d26de251a93a220d82d6046ceb4b0ae0bc021691d9f'
REPAIRED_LAST = '93baef25b12e1a6394864564018dc7a781a7f710bd9488738538f468bfc3161b'
REPAIR_FOLDER = 'c3333-pattern-final-normalization-repair-v1'
FINAL = 'PatternNormalization35Review'


def pinned(path, digest):
    data = path.read_bytes()
    assert meta(data)['sha256'] == digest, path
    return data


def exact_profile(request):
    """Verify the real 17/183 predecessor, all 18 requested sources and 191 names."""
    if not __debug__:
        raise RuntimeError('Profile verification requires assertions enabled.')
    previous = json.loads(pinned(ROOT / V11 / 'helper-request.json', V11_REQUEST))
    obs = ROOT / 'bridge-observations' / str(V11_RUN)
    raw = json.loads(pinned(obs / 'recovered/research-helper-receipt.json', V11_RECEIPT))
    recovery = json.loads(pinned(obs / 'recovered/receipt-readback.json', V11_RECOVERY))
    evidence = json.loads(pinned(obs / 'artifact-integrity.json', V11_INTEGRITY))
    assert recovery['run_id'] == evidence['run_id'] == V11_RUN and recovery['job_id'] == V11_JOB
    assert raw['evidence_commit'] == recovery['commit'] == evidence['commit'] == V11_HEAD
    assert recovery['receipt_sha256'] == evidence['raw_receipt_sha256'] == V11_RECEIPT
    assert raw['request_sha256'] == recovery['input_sha256']['request'] == V11_REQUEST
    assert evidence['artifact_id'] == 15827981106 and evidence['zip_bytes'] == 4229881
    assert evidence['zip_sha256'] == '23b7c6421f9331cfc19c5b34912bcfbb36f37a74f26a420ae20afbe0b66b4296'
    assert evidence['integrity_passed'] and evidence['all_source_and_stdout_stderr_hashes_match']
    assert evidence['all_successful_olean_hashes_match'] and evidence['compile_ledger_exactly_matches']
    assert raw['helper_check_passed'] is recovery['passed'] is evidence['hosted_helper_check_passed'] is False
    assert raw['diagnostic_failed_modules'] == evidence['failed_modules'] == [FINAL]
    assert not raw['diagnostic_skipped_modules'] and not evidence['skipped_modules']
    assert raw['diagnostic_audit_scope'] == evidence['audit_scope'] == 'successful_modules_only'
    old = previous['modules']
    modules = request['modules']
    assert request['packet_kind'] == previous['packet_kind'] == 'hosted_lean_bridges' and request['packet_revision'] == 12
    assert len(old) == len(modules) == 18 and old[-1]['name'] == FINAL
    assert (old[-1]['sha256'],modules[-1]['sha256']) == (V11_LAST, REPAIRED_LAST)
    assert request['pins'] == previous['pins'] and request['resource_policy'] == previous['resource_policy']
    assert request['research_helpers_only'] is True and request['all_191_report_names_retained'] is True
    assert request['diagnostic_reports_added_to_full_inventory'] == 0
    assert all(request[k] is False for k in ['official_checked','full_root_accepted','publication_ready'])
    rows = raw['compile_ledger']['modules']
    gate = request['previous_v11_failure']
    for key,expected in [('run_id',V11_RUN),('job_id',V11_JOB),('evidence_commit',V11_HEAD),
            ('receipt_sha256',V11_RECEIPT),('recovery_sha256',V11_RECOVERY),('artifact_integrity_sha256',V11_INTEGRITY),
            ('artifact_sha256',evidence['zip_sha256']),('observed_reports',183),('required_reports',191),
            ('accepted_modules',17),('audit_scope','successful_modules_only')]:
        assert gate[key] == expected, key
    for key in ['previous_full_run','previous_false_receipt_sha256','successful_adjacent_pair_diagnostic',
                'previous_post12_sibling_evidence','previous_pair_v1_failure','repaired_transpose_module_sha256']:
        assert request[key] == previous[key], key
    assert request['repaired_final_module_sha256'] == REPAIRED_LAST
    source_dir = ROOT/REPAIR_FOLDER
    source_manifest = json.loads(pinned(source_dir/'MANIFEST.json',request['final_normalization_source_manifest_sha256']))
    original_file = FINAL+'.lean'
    entries = {r['path']:r for r in source_manifest['files']}
    assert entries[original_file]['sha256'] == REPAIRED_LAST and entries[original_file]['bytes'] == 5614
    repaired = pinned(source_dir/original_file,REPAIRED_LAST)
    pinned(source_dir/'source.diff','ec662c4cbc0b512200fdbab59e7fe19af05897ae2b7a4324167c02dec9e4feb1')
    for i,(before,after,row) in enumerate(zip(old,modules,rows,strict=True)):
        for key in ('name','declarations','source','imports','local_imports'):
            assert after.get(key) == before.get(key), (before['name'],key)
        assert row['module'] == before['name'] and row['source_sha256'] == before['sha256']
        old_bytes = pinned(ROOT/V11/before['source'],before['sha256'])
        new_bytes = pinned(ROOT/PACKET/after['source'],after['sha256'])
        if i < 17:
            assert after['sha256'] == before['sha256'] and new_bytes == old_bytes
            assert row['kernel_compile_success'] and row['exit_code'] == 0 and row['stopped_for'] is None
        else:
            assert row['kernel_compile_success'] is False and row['exit_code'] == 1 and row['stopped_for'] is None
            assert row['compiler_errors'] and row['cgroup_memory_events_before'] == row['cgroup_memory_events_after']
            expected = old_bytes.decode()
            changes = [
                ('  · simp only [normalizeFamily, if_pos selected]\n    exact ⟨packing, rfl, rfl⟩',
                 '  · have unchanged : normalizeFamily i F = F := by\n      simp only [normalizeFamily, if_pos selected]\n    rw [unchanged]\n    exact ⟨packing, rfl, rfl⟩'),
                ('(F : Family) (variable : ℕ)', '(F : Family) (flagId : ℕ)'),
                ('flag i = variable ∧', 'flag i = flagId ∧'),
                ('∃ variable ∈ representativeFlags, patternFlagValue G variable', '∃ flagId ∈ representativeFlags, patternFlagValue G flagId'),
            ]
            for original, replacement in changes:
                assert expected.count(original) == 1
                expected = expected.replace(original,replacement)
            assert expected.encode() == repaired == new_bytes
    names = [n for m in modules for n in m['declarations']]
    audited = [n for m in modules[:-1] for n in m['declarations']]
    assert len(names) == len(set(names)) == 191 and len(audited) == 183 and len(modules[-1]['declarations']) == 8
    assert audited == raw['compile_ledger']['audit_theorem_names'] and set(audited) == set(raw['axioms'])
    assert evidence['axiom_report_count'] == raw['observed_axiom_report_count'] == 183
    assert all(set(axioms) <= {'propext','Classical.choice','Quot.sound'} for axioms in raw['axioms'].values())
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
    assert receipt['packet_kind'] == 'hosted_lean_bridges' and receipt['packet_revision'] == 12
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
    assert isinstance(recovery['passed'], bool) and isinstance(receipt['helper_check_passed'], bool)
    assert recovery['passed'] == (len(recovery['gates']) == 23 and all(v is True for v in recovery['gates'].values()))
    assert receipt['pins'] == request['pins']
    assert integrity['request_driver_shell_match_frozen_packet'] and integrity['compile_ledger_exactly_matches']
    assert integrity['all_successful_olean_hashes_match'] and integrity['all_source_and_stdout_stderr_hashes_match']
    if recovery['passed']:
        assert job['conclusion'] == 'success' and receipt['exit_code'] == recovery['finalizer_exit'] == 0
        assert receipt['pinned_inputs_verified'] and receipt['compile_ledger']['all_modules_compiled']
        assert receipt['compile_ledger']['audit']['kernel_compile_success']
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
                     'prepare_repaired_modular_v12_completed_results.py', 'bridge-v3-readback.json',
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
        'previous_partial_full_bridge_run': V11_RUN, 'previous_partial_job': V11_JOB,
        'previous_partial_head': V11_HEAD, 'previous_partial_raw_receipt_sha256': V11_RECEIPT,
        'previous_compiled_module_count': 17, 'previous_allowed_reports': 183,
        'previous_failed_module': FINAL, 'previous_failed_source_sha256': V11_LAST,
        'repaired_final_source_sha256': REPAIRED_LAST, 'final_original_names_required': 8,
        'final_repair_source_manifest_sha256': request['final_normalization_source_manifest_sha256'],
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
        'Run 47307224294 accepted 183 reports from 17 modules. This request recompiles those '
        'exact sources and the repaired final Pattern module. It requires all 191 original declarations '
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
