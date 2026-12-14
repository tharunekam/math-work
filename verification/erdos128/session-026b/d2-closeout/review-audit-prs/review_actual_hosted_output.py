#!/usr/bin/env python3
"""Independently review genuine E128 hosted output in RAM; never execute its code."""
from pathlib import Path, PurePosixPath
from datetime import datetime, timezone
import binascii
import hashlib
import io
import json
import math
import os
import stat
import subprocess
import zipfile

ROOT = Path(__file__).resolve().parents[1]
ACTUAL = ROOT / 'actual/run-49292684017-1'
OUT = ROOT / 'review-audit-prs/actual-final'
SOURCE = '7263e631ff832b440b1e26bac26dadfca8cb52b9'
ACTIVATION = '5dc514b90858320a1bee529254ed57f1e80a48ef'
BASE = 'verification/erdos128/session-026b/d2-closeout'
WORKFLOW = '.github/workflows/erdos128-d2-receipt-closeout-session-026b.yml'
REPO = '/home/runner/work/math-work/math-work'
WORK = '/home/runner/work/_temp/e128-d2-audit-work'
OUTPUT = '/home/runner/work/_temp/e128-d2-audit-output'
ROLES = [f's{i:02d}' for i in range(24)]
EXPECTED_COUNTS = {'shards': 24, 'leaves': 1272, 'strict_compile_kernel_pairs': 1676, 'named_axiom_reports': 11010,
                   'final_raw_proof_commands': 1472, 'final_fresh_pairs': 44, 'final_named_reports': 1314,
                   'final_literal_contracts': 5, 'final_imported_modules': 1286, 'final_source_modules': 1329,
                   'final_data_inputs': 7, 'final_object_metadata_entries': 1330}
CHECKS, GIT_READS = [], []


def bind(raw):
    return {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}


def fb(path):
    return {'path': str(path), **bind(path.read_bytes())}


def bound(row):
    return {k: row[k] for k in ('bytes', 'sha256', 'git_blob')}


def need(value, message, evidence=None):
    row = {'check': message, 'passed': bool(value)}
    if evidence is not None:
        row['evidence'] = evidence
    CHECKS.append(row)
    if not value:
        raise AssertionError(message)


def js(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            if key in result:
                raise ValueError('Duplicate JSON key: ' + key)
            result[key] = value
        return result
    return json.loads(raw, object_pairs_hook=pairs, parse_constant=lambda x: (_ for _ in ()).throw(ValueError('Nonfinite JSON: ' + x)))


def local_json(path):
    return js(path.read_bytes())


def git_read(args):
    argv = ['git', '-C', str(ROOT.parent / 'e128-coordination-026b'), *args]
    p = subprocess.run(argv, env=dict(os.environ, GIT_NO_LAZY_FETCH='1', GIT_OPTIONAL_LOCKS='0', GIT_TERMINAL_PROMPT='0'),
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=30)
    GIT_READS.append({'argv': argv, 'exit_code': p.returncode, 'stdout': bind(p.stdout), 'stderr': bind(p.stderr), 'cache_only': True})
    need(p.returncode == 0 and p.stderr == b'', 'Immutable cache-only Git read: ' + ' '.join(args))
    return p.stdout


def main():
    need(not OUT.exists(), 'Fresh independent actual review output')
    OUT.mkdir()
    outer_path = ACTUAL / 'outer-authentication.json'
    outer_raw = outer_path.read_bytes()
    need(bind(outer_raw) == {'bytes': 646316, 'sha256': '9bbb2b63f1356ec33b933c294c4764ca6d2cb4845a0ed9922ef5c2934c229084',
                           'git_blob': '2af3bae1e01107e2d4b09e3b9dd663ce14bd6115'}, 'Exact genuine outer report body')
    outer = js(outer_raw)
    invocation = local_json(ACTUAL / 'outer-invocation.json')
    stdout_raw, stderr_raw = (ACTUAL / 'outer.stdout').read_bytes(), (ACTUAL / 'outer.stderr').read_bytes()
    stdout = js(stdout_raw)
    need(outer['status'] == 'AUTHENTICATED_HOSTED_ORIGINAL_D2_RECEIPT_AUDIT_NO_NEW_OBJECT_BODY_REHASH' and
         outer['complete'] is True and outer['exit_code'] == 0 and outer['require_pass_requested'] is True,
         'Frozen outer reader genuinely accepted under --require-pass')
    need(outer['checked_count'] == len(outer['checks']) == 4834 and not outer['failed_checks'] and
         all(c['passed'] is True for c in outer['checks']), 'All4834 actual outer checks passed')
    need(invocation['exit_code'] == 0 and invocation['report'] == bind(outer_raw) and
         invocation['stdout'] == bind(stdout_raw) and invocation['stderr'] == bind(stderr_raw) and stderr_raw == b'',
         'Real outer invocation exit and exact stdout/stderr/report agree')
    need(stdout == {'checks': 4834, 'complete': True, 'exit_code': 0, 'report': bind(outer_raw), 'status': outer['status']},
         'Outer raw stdout identifies its exact complete report')
    need(invocation['reader'] == bind((ROOT / 'controls/authenticate_audit_output.py').read_bytes()) == outer['reader'] and
         invocation['reader']['sha256'] == '8c5904c831f1ea0a5540a6bbf59047e130cc8cf557d63849c4c2c46e630b4fe9',
         'Exactly the approved outer reader executed; current reader bytes unchanged')
    outer_argv = invocation['argv']
    need(outer_argv[1] == '-I' and outer_argv[-1] == '--require-pass' and outer['argv'] == outer_argv[2:],
         'Actual outer command uses isolated Python and explicit require-pass with identical report argv')
    outer_options = dict(zip(outer_argv[3:-1:2], outer_argv[4:-1:2], strict=True))
    need(outer_options == {'--archive': str(ACTUAL / 'artifact.zip'), '--metadata': str(ACTUAL / 'metadata.json'),
         '--source-manifest': str(ROOT / 'source-control-manifest.json'),
         '--manifest-sha256': '4be4c0682b6fa41aeb19191429b6e35c15dd3c4330bb0ecf4f407102397024c6',
         '--source-commit': SOURCE, '--activation-commit': ACTIVATION,
         '--workflow-sha256': 'b79ee412fd6be0a67df000e31bc302fc90718d59ccc165665b68cd1596a2154a',
         '--output': str(outer_path)}, 'Every outer CLI path and immutable source/workflow parameter is exact')
    need(0 <= invocation['elapsed_seconds'] <= invocation['timeout_seconds'] == 180 and
         invocation['original_native_proof_reexecuted'] is False, 'Actual outer elapsed/timeout and no-native boundary preserved')

    run, jobs, artifacts, metadata = [local_json(ACTUAL / n) for n in ['run.json', 'jobs.json', 'artifacts.json', 'metadata.json']]
    need(metadata == {'run': run, 'jobs': jobs, 'artifacts': artifacts, 'artifact': artifacts['artifacts'][0]},
         'Aggregate metadata is exactly the separate raw REST responses')
    need(run['id'] == 49292684017 and run['run_attempt'] == 1 and run['workflow_id'] == 453573856 and
         run['head_sha'] == ACTIVATION and run['head_branch'] == 'swarm/problem-Erdos128.erdos_128' and
         run['path'] == WORKFLOW and run['status'] == 'completed' and run['conclusion'] == 'success' and
         run['repository']['full_name'] == 'tharunekam/math-work', 'Actual successful hosted run identity')
    need(jobs['total_count'] == len(jobs['jobs']) == 1, 'Exactly one genuine hosted receipt-audit job')
    job = jobs['jobs'][0]
    need(job['id'] == 151663924591 and job['run_id'] == run['id'] and job['head_sha'] == ACTIVATION and
         job['status'] == 'completed' and job['conclusion'] == 'success', 'Exact actual job completed successfully')
    need(len(job['steps']) == 8 and all(s['status'] == 'completed' and s['conclusion'] == 'success' for s in job['steps']),
         'All eight actual job/setup/cleanup steps succeeded')
    need(artifacts['total_count'] == len(artifacts['artifacts']) == 1, 'Exactly one actual hosted output artifact')
    artifact = artifacts['artifacts'][0]
    archive = (ACTUAL / 'artifact.zip').read_bytes()
    archive_binding = bind(archive)
    need(archive_binding == {'bytes': 1345389, 'sha256': 'ec075499cb4dd90146ad2e9e9ab39ac4b902dc2551e331ab855186bb6485f705',
                            'git_blob': '4a776b69dd796c06bd792088f52340f92f24ac13'}, 'Complete original downloaded output ZIP identity')
    need(artifact['id'] == 16752864163 and artifact['size_in_bytes'] == len(archive) and
         artifact['digest'] == 'sha256:' + archive_binding['sha256'] and artifact['expired'] is False and
         artifact['workflow_run']['id'] == run['id'] and artifact['workflow_run']['head_sha'] == ACTIVATION,
         'Raw API artifact ID/size/digest/cohort match the complete ZIP')
    need(outer['original_output_zip'] == archive_binding and outer['actual_metadata'] == bind((ACTUAL / 'metadata.json').read_bytes()),
         'Outer report binds exactly these actual metadata and ZIP bytes')
    transport = local_json(ACTUAL / 'transport.json')
    need(transport['artifact'] == archive_binding and transport['artifact_id'] == artifact['id'] and
         transport['run_id'] == run['id'] and transport['actual_api_size_and_sha256_matched'] is True and
         transport['signed_url_persisted'] is False, 'Actual retained transport receipt agrees without exposing signed credentials')

    files, inventory, expanded = {}, {}, 0
    with zipfile.ZipFile(io.BytesIO(archive)) as z:
        infos = z.infolist()
        need(len(infos) == 288, 'Exact complete actual output ZIP member count')
        for info in infos:
            name = info.filename
            need(name not in files and not info.is_dir() and not info.flag_bits & 1 and
                 stat.S_IFMT(info.external_attr >> 16) in (0, stat.S_IFREG) and
                 not name.startswith('/') and '\\' not in name and ':' not in name and
                 all(p not in ('', '.', '..') for p in name.split('/')), 'Safe unique regular archive member: ' + name)
            raw = z.read(info)
            need(len(raw) == info.file_size and binascii.crc32(raw) & 0xffffffff == info.CRC,
                 'Complete original length and CRC: ' + name)
            files[name], inventory[name] = raw, bind(raw)
            expanded += len(raw)
    need(expanded == 18449151 and len(files) == 288, 'All output bytes read in RAM; no extraction to disk')
    need(outer['zip_inventory'] == {'all_member_crc_checked': True, 'directories': 0, 'expanded_bytes': expanded,
                                   'files': 288, 'members': 288}, 'Outer archive dimensions agree independently')
    need(outer['complete_output_file_bindings'] == [{'path': p, **inventory[p]} for p in sorted(files)],
         'Every outer output-file binding agrees with actual ZIP body hashes')
    j = lambda name: js(files[name])
    def ref(row, label):
        need(row['path'] in files and bound(row) == inventory[row['path']], 'Actual archived binding: ' + label)
        return files[row['path']]
    manifest = j('AUDIT_OUTPUT_MANIFEST.json')
    need(manifest['files'] == [{'path': p, **inventory[p]} for p in sorted(files) if p != 'AUDIT_OUTPUT_MANIFEST.json'],
         'Complete output manifest covers exactly every other member')
    need(manifest['complete'] is True and manifest['audit_activation_commit'] == ACTIVATION and
         manifest['scope'] == 'd2_full_receipt_closeout_026b', 'Exact successful output manifest cohort')
    need(not any('failure.json' in p or 'workflow-failure' in p for p in files), 'Successful packet contains no hidden failure-prefix marker')
    summary = j('audit-summary.json')
    need(summary['status'] == 'COMPLETE_ORIGINAL_D2_RECEIPT_AUDIT_NO_NEW_OBJECT_BODY_REHASH' and summary['complete'] is True and
         summary['counts'] == outer['counts'] == EXPECTED_COUNTS, 'Actual coordinator/outer counts and completed receipt-only scope agree')

    source_raw = git_read(['show', SOURCE + ':' + BASE + '/source-control-manifest.json'])
    claim_raw = git_read(['show', SOURCE + ':' + BASE + '/claim.json'])
    template = git_read(['show', SOURCE + ':' + BASE + '/controls/prepared-workflow.yml'])
    workflow = git_read(['show', ACTIVATION + ':' + WORKFLOW])
    diff = git_read(['diff-tree', '--no-commit-id', '--name-only', '-r', SOURCE, ACTIVATION])
    need(diff.decode().splitlines() == [WORKFLOW], 'Corrected activation changes only the owned workflow')
    need(source_raw == files['provenance/source-control-manifest.json'] == (ROOT / 'source-control-manifest.json').read_bytes() and
         bind(source_raw)['sha256'] == '4be4c0682b6fa41aeb19191429b6e35c15dd3c4330bb0ecf4f407102397024c6',
         'Actual archived/current manifest equals immutable source2 body')
    need(claim_raw == files['provenance/source-claim.json'] and bind(claim_raw)['sha256'] ==
         '84f4540260f5ae0d38607539cab246df38964265d5f206cc8388d79cf4ff5a95', 'Actual source claim is exact source2 metadata')
    need(bind(template)['sha256'] == 'bc4acb793e7e3520c1e305137985e25bee297d62c871175dfb42f6ad5308e70d' and
         workflow == files['provenance/prepared-workflow.yml'] == template.replace(b'@@SOURCE_PACKET_COMMIT@@', SOURCE.encode()).replace(
             b'@@SOURCE_MANIFEST_SHA256@@', bind(source_raw)['sha256'].encode()) and
         bind(workflow)['sha256'] == 'b79ee412fd6be0a67df000e31bc302fc90718d59ccc165665b68cd1596a2154a',
         'Actual workflow is exactly the reviewed context repair with only two immutable substitutions')
    source_manifest, source_claim = js(source_raw), js(claim_raw)
    need(source_claim['current_acceptance'] is False and source_claim['remaining_receipt_obligations'] == 3 and
         source_claim['adopted_original_scopes'] == ['d2_literal_core_two_fifths_46fb', 'd2_rows_one_four_46fb'],
         'Actual job began from exactly the owned three-obligation receipt scope, not a prior success claim')
    paths = [row['path'] for row in source_manifest['source_files']]
    tree = git_read(['ls-tree', '-r', '-z', SOURCE, '--', *paths])
    mapping = {item.split(b'\t', 1)[1].decode(): item.split(b'\t', 1)[0].split()[-1].decode() for item in tree.split(b'\0') if item}
    need(mapping == {row['path']: row['git_blob'] for row in source_manifest['source_files']}, 'All six source2 role identities belong to the actual immutable Git tree')
    control = j('provenance/control-bindings.json')
    need(control['source_files'] == [{**row, 'source_commit': SOURCE} for row in source_manifest['source_files']] and
         control['original_controls'] == source_manifest['original_controls'] and len(control['original_controls']) == 23 and
         control['all_original_controls_verified_before_import'] is True, 'Genuine hosted control materialization matches all six roles and23 original inputs')
    role_pins = {row['role']: bound(row) for row in source_manifest['source_files']}
    for row in source_manifest['source_files']:
        need(bind((ROOT / row['path'].removeprefix(BASE + '/')).read_bytes()) == bound(row), 'All currently frozen role bodies remain unchanged: ' + row['role'])
    for phase in ['start', 'finish']:
        record = j('ownership/' + phase + '/record.json')
        claim = j('ownership/' + phase + '/claim.json')
        ledger = files['ownership/' + phase + '/ledger.md']
        need(claim == source_claim and bound(record['claim']) == bind(claim_raw) and bound(record['ledger']) == bind(ledger),
             'Actual fresh ownership claim and ledger hashes agree: ' + phase)
        latest = record['latest_explicit_scope_record']
        need(record['active'] is True and record['scope'] == 'd2_full_receipt_closeout_026b' and
             record['session_id'] == latest['owner'] == 'sess-20261214-0607-026b' and latest['status'] == 'CLAIMED' and
             ledger.decode().splitlines()[latest['line_number'] - 1] == latest['text'] and
             latest['text'].startswith('CLAIMED(sess-20261214-0607-026b,') and ': d2_full_receipt_closeout_026b ' in latest['text'],
             'Exact task-bound own claim is active in the real full ledger: ' + phase)
        ref(summary['ownership_' + phase], 'summary ownership ' + phase)
    context = j('provenance/activation-context.json')
    need(context['run_id'] == run['id'] and context['run_attempt'] == 1 and context['audit_activation_commit'] == ACTIVATION and
         context['source_packet_commit'] == SOURCE and context['source_control_manifest_sha256'] == bind(source_raw)['sha256'] and
         context['workflow_sha256'] == bind(workflow)['sha256'] and context['read_only_permissions'] == {'contents': 'read', 'actions': 'read'},
         'Hosted activation context matches actual run, immutable source and read-only permissions')

    operations = j('operations/commands.json')['commands']
    need(len(operations) == outer['transport_commands'] == 141 and [r['number'] for r in operations] == list(range(141)),
         'Complete sequential141 transport/identity operations preserved')
    by_label = {row['label']: row for row in operations}
    need(len(by_label) == 141, 'All operation labels unique')
    for row in operations:
        need(row['exit_code'] == 0 and row['timed_out'] is False and row['output_limit_exceeded'] is False and
             math.isfinite(row['elapsed_seconds']) and 0 <= row['elapsed_seconds'] <= row['timeout_seconds'] + 1,
             'Actual operation succeeded within its recorded bounds: ' + row['label'])
        ref(row['stderr'], 'operation stderr ' + row['label'])
        if 'stdout' in row:
            ref(row['stdout'], 'operation stdout ' + row['label'])
        else:
            need(row['stdout_external']['uploaded'] is False and row['stdout_external']['path'].startswith(WORK + '/'),
                 'Unuploaded materialized body is explicitly external, not claimed locally rehashed: ' + row['label'])
        argv = row['argv']
        need((argv[:3] == ['git', '-C', REPO] and argv[3] in ['rev-parse', 'show', 'fetch', 'merge-base']) or argv[:2] == ['gh', 'api'],
             'Every actual transport operation is read-only Git or API metadata: ' + row['label'])
    for number, row in enumerate(source_manifest['original_controls']):
        first, body = by_label['original-control-' + str(number) + '-object'], by_label['original-control-' + str(number) + '-bytes']
        need(bound(first['stdout_external']) == bind((row['git_blob'] + '\n').encode()) and
             bound(body['stdout_external']) == bound(row) and body['argv'] == ['git', '-C', REPO, 'show', '557df7a130380f9fa441082580f8239fcf2c6bf9:' + row['path']],
             'Actual pinned Git object/body read is bound for original control: ' + row['path'])

    archives = j('provenance/archive-bindings.json')
    need(archives == summary['original_archive_bindings'] == outer['original_archive_bindings'] and len(archives) == 25 and
         [a['role'] for a in archives] == ROLES + ['final'] and sum(a['bytes'] for a in archives) == 254127728,
         'All25 genuine original receipt ZIP materializations agree and total254127728 bytes')
    archive_map = {a['role']: a for a in archives}
    original_metadata = j('metadata/final-metadata.json')
    original_artifacts = {a['id']: a for a in original_metadata['artifacts']['artifacts']}
    for row in archives:
        need(row['archive_commit'] == '4cc6987098a87798c8092a539febecbe2004302e' and
             row['artifact'] == original_artifacts[row['artifact']['id']] and row['actual_git_object'] == row['git_blob'] and
             row['materialized_sha256_verified'] is True and row['materialized_git_blob_verified'] is True and
             bound(by_label['archive-' + row['role'] + '-bytes']['stdout_external']) == bound(row),
             'Original archive cohort/Git/body read and actual REST identity: ' + row['role'])

    reader_rows, total_pairs, total_named = [], 0, 0
    plan = j('provenance/original-plan.json')
    final = j('readers/final/receipt-authentication.json')
    final_shards = {x['shard_id']: x for x in final['shard_reports']}
    original_identity = {'run_id': '49250059132', 'run_attempt': '1', 'control_commit': '557df7a130380f9fa441082580f8239fcf2c6bf9', 'workspace': REPO}
    outer_invocations = {row['role']: row for row in outer['reader_invocations']}
    need(set(outer_invocations) == set(summary['readers']) == set(ROLES + ['final']), 'All25 actual reader roles appear exactly once')
    for role in ROLES + ['final']:
        prefix = 'readers/' + role + '/'
        inv = j(prefix + 'invocation.json')
        report = j(prefix + 'receipt-authentication.json')
        report_raw = files[prefix + 'receipt-authentication.json']
        out_raw, err_raw = files[prefix + 'stdout.txt'], files[prefix + 'stderr.txt']
        small = js(out_raw)
        need(inv['role'] == role and inv['exit_code'] == 0 and inv['timed_out'] is False and
             inv['output_limit_exceeded'] is False and err_raw == b'' and math.isfinite(inv['elapsed_seconds']) and
             0 <= inv['elapsed_seconds'] <= inv['timeout_seconds'] == (1800 if role == 'final' else 600),
             'Actual successful isolated reader invocation and bounds: ' + role)
        for kind, row in summary['readers'][role].items():
            ref(row, role + ' summary ' + kind)
        need(inv['report'] == {'path': prefix + 'receipt-authentication.json', **bind(report_raw)} and
             inv['stdout'] == {'path': prefix + 'stdout.txt', **bind(out_raw)} and inv['stderr'] == {'path': prefix + 'stderr.txt', **bind(err_raw)} and
             small['report'] == bind(report_raw), 'Actual report/raw streams/stdout report identity agree: ' + role)
        need(outer_invocations[role] == {'elapsed_seconds': inv['elapsed_seconds'], 'exit_code': 0,
             'invocation': inventory[prefix + 'invocation.json'], 'report': bind(report_raw), 'role': role},
             'Outer authenticated invocation matches its actual raw record: ' + role)
        need(inv['cwd'] == WORK and inv['argv'][:2] == ['/usr/bin/python3', '-I'], 'Reader cwd and actual isolated interpreter: ' + role)
        if role != 'final':
            expected_argv = ['/usr/bin/python3', '-I', WORK + '/receipt-only-authenticator.py', '--artifact', WORK + '/archives/' + role + '.zip',
                             '--metadata', OUTPUT + '/metadata/' + role + '-artifact.json', '--role', role,
                             '--extract', WORK + '/shards/' + role + '/extracted', '--output', OUTPUT + '/' + prefix + 'receipt-authentication.json']
            need(inv['argv'] == expected_argv, 'Exact unchanged original shard-reader argv: ' + role)
            spec = next(s for s in plan['shards'] if s['id'] == role)
            checked = report['strict_proof_authentication']
            need(report['status'] == 'SHARD_GATES_PASSED_RECEIPT_AUTHENTICATED' and report['shard_id'] == role and
                 report['identity'] == original_identity and report['local_auditor'] == role_pins['shard_reader'] and
                 report['leaf_ids'] == spec['leaf_ids'] and report['leaves'] == 53, 'Original reader, source cohort and exact leaf coverage: ' + role)
            need(checked['strict_compile_kernel_pairs'] == 68 and checked['named_axiom_targets'] == 404 and
                 checked['runtime_identity'] == final['final_proof_authentication']['runtime_identity'], 'Actual original gate counts and runtime cohort: ' + role)
            need(report['original_zip'] == bound(archive_map[role]) and report['artifact'] == archive_map[role]['artifact'] and
                 final_shards[role]['report'] == bind(report_raw) and final_shards[role]['bundle'] == report['bundle'],
                 'Shard report links actual original ZIP/API identity and final manifest: ' + role)
            need(report['object_body_reauthentication_performed_locally'] is False and report['original_D2_donor_proved'] is False and
                 report['full_Erdos128_proved'] is False and report['registered_stock_verdict'] is None,
                 'Conditional shard/no-new-body boundary retained: ' + role)
            total_pairs += checked['strict_compile_kernel_pairs']
            total_named += checked['named_axiom_targets']
        else:
            expected_argv = ['/usr/bin/python3', '-I', WORK + '/authenticate_final_receipt.py', '--control-root', WORK + '/control',
                             '--plan', WORK + '/control/verification/erdos128/session-46fb/shards/full-d2/plans/full-d2.json',
                             '--archive', WORK + '/archives/final.zip', '--receipt', WORK + '/final/extracted',
                             '--metadata', OUTPUT + '/metadata/final-metadata.json', '--shard-reports', OUTPUT + '/readers',
                             '--output', OUTPUT + '/readers/final/receipt-authentication.json', '--require-pass']
            need(inv['argv'] == expected_argv and report['argv'] == expected_argv[2:], 'Exact approved final-reader argv and require-pass')
            need(report['reader'] == role_pins['final_reader'] and report['complete'] is True and report['exit_code'] == 0 and
                 report['require_pass_requested'] is True and report['checked_count'] == len(report['checks']) == 73100 and
                 not report['failed_checks'] and all(c['passed'] is True for c in report['checks']), 'All73100 actual final checks passed under the approved reader')
            need(report['counts'] == EXPECTED_COUNTS and report['original_zip'] == bound(archive_map['final']) and
                 report['zip_inventory'] == {'all_members_crc_checked': True, 'directories': 0, 'expanded_bytes': 106513333, 'files': 4417, 'members': 4417},
                 'Actual full original final ZIP receipt and exact original coverage dimensions')
            need(report['allowed_axioms'] == ['propext', 'Classical.choice', 'Quot.sound'] and
                 report['final_literal_contract']['sha256'] == '9a3c149348948035b8b45e4872e83688bc7260e3f54c2e1ca882df76f6c07653' and
                 report['final_literal_contract']['theorems'] == ['E128Expected46fb.literal_core_mask', 'E128Expected46fb.exact_donor',
                 'E128Expected46fb.exact_registered_donor', 'E128Expected46fb.exact_rows', 'E128Expected46fb.exact_transfer'],
                 'Exact five original full literal contracts and standard-only axiom allowance')
            total_pairs += report['final_proof_authentication']['strict_compile_kernel_pairs']
            total_named += report['final_proof_authentication']['named_axiom_targets']
        reader_rows.append({'role': role, 'report': bind(report_raw), 'invocation': inventory[prefix + 'invocation.json'],
                            'elapsed_seconds': inv['elapsed_seconds'], 'exit_code': 0, 'stderr_bytes': 0})
    need(total_pairs == 1676 and total_named == 11010, 'Independent sum of actual24 shard plus final gate totals')
    for field in ['new_lean_or_kernel_execution', 'archive_code_executed', 'new_object_body_reauthentication',
                  'new_object_header_validation', 'new_full_runtime_archive_or_binary_body_rehash',
                  'full_Erdos128_proved', 'registered_H2_proved', 'upstream_submission_or_merge']:
        need(final[field] is False, 'Final report explicitly retains scope limit: ' + field)
    need(final['registered_stock_verdict'] is None and final['original_same_run_object_body_authentication_record_reconciled'] is True and
         final['original_48_zip_download_member_metadata_reconciled'] is True and len(final['original_download_metadata_inventories']) == 48 and
         all(x['new_object_body_rehash'] is False for x in final['original_download_metadata_inventories']),
         'Original48 metadata inventories are reconciled without claiming a new object-body rehash')
    need(len(final['imported_metadata_union']) == 1286 and len(final['original_omitted_object_index']) == 1330 and
         all(x['body_rehashed_by_this_reader'] is False for x in final['original_omitted_object_index']),
         'Complete imported/omitted metadata dimensions retain explicit body omission boundary')

    job_log = (ACTUAL / 'job.log').read_text(encoding='utf-8-sig')
    printed = []
    for line in job_log.splitlines():
        payload = line.partition(' ')[2]
        if payload.startswith('{'):
            try:
                printed.append(js(payload))
            except (ValueError, TypeError):
                pass
    for role in ROLES:
        matches = [x for x in printed if x.get('role') == role]
        need(matches == [{'role': role, 'status': 'SHARD_GATES_PASSED_RECEIPT_AUTHENTICATED',
                          'report': summary['readers'][role]['report']}], 'Actual job log independently echoes the exact shard report: ' + role)
    matches = [x for x in printed if x.get('status') == summary['status']]
    need(matches == [{'status': summary['status'], 'complete': True, 'exit_code': 0,
         'summary': {'path': 'audit-summary.json', **inventory['audit-summary.json']},
         'manifest': {'path': 'AUDIT_OUTPUT_MANIFEST.json', **inventory['AUDIT_OUTPUT_MANIFEST.json']}}],
         'Actual job log independently echoes complete coordinator summary and output-manifest hashes')
    warnings = [line for line in job_log.splitlines() if '##[warning]' in line]
    need(len(warnings) == 1 and 'Node.js 20 is deprecated' in warnings[0], 'Actual action-runtime warning is retained; no warning-free job claim')

    failures = []
    for rid, head in [(49290881966, '8f4d4dc5ef1c3b5b6dcecbed4ba48954bab840ff'), (49292558796, SOURCE)]:
        folder = ROOT / ('actual/run-' + str(rid) + '-1')
        failed, nojobs, noartifacts = [local_json(folder / n) for n in ['run.json', 'jobs.json', 'artifacts.json']]
        need(failed['id'] == rid and failed['head_sha'] == head and failed['run_attempt'] == 1 and
             failed['status'] == 'completed' and failed['conclusion'] == 'failure' and
             nojobs == {'total_count': 0, 'jobs': []} and noartifacts == {'total_count': 0, 'artifacts': []},
             'Prior real zero-job failure preserved without receipt execution: ' + str(rid))
        failures.append({'run_id': rid, 'head_sha': head, 'jobs': 0, 'artifacts': 0,
                         'raw_metadata': [fb(folder / n) for n in ['run.json', 'jobs.json', 'artifacts.json']]})
    semantic_path = ROOT / 'review-outer-index/actual-final/actual-final-source-scope-review.json'
    semantic = local_json(semantic_path)
    need(bind(semantic_path.read_bytes())['sha256'] == '36c139bc77a72ee179aaaa243ea3b6e9d4413b80bbc1fe01c4ad47259c09fa63',
         'Separate297-check actual mathematical/source-semantic peer review is preserved and bound')
    need(bind((ACTUAL / 'artifact.zip').read_bytes()) == archive_binding and bind(outer_path.read_bytes()) == bind(outer_raw),
         'Original artifact and frozen outer report remain byte-identical after independent review')
    report = {'schema_version': 1, 'session_id': 'sess-20261214-0607-026b', 'scope': 'd2_full_receipt_closeout_026b',
              'status': 'ACTUAL_SOURCE_BOUND_E128_D2_RECEIPT_CLOSEOUT_REVIEW_PASS',
              'created_at_utc': datetime.now(timezone.utc).isoformat(),
              'checks_passed': len(CHECKS), 'checks_failed': 0, 'checks': CHECKS,
              'blocking_findings': [], 'parent_can_complete_exact_owned_receipt_scope': True,
              'actual_run': {'id': run['id'], 'attempt': 1, 'job_id': job['id'], 'workflow_id': run['workflow_id'], 'activation': ACTIVATION},
              'source_packet_commit': SOURCE, 'source_manifest': bind(source_raw), 'source_claim': bind(claim_raw),
              'workflow': bind(workflow), 'original_output_zip': archive_binding,
              'zip_inventory': {'members': 288, 'regular_files': 288, 'expanded_bytes': expanded, 'all_crc_and_bodies_checked': True},
              'complete_output_file_bindings': [{'path': p, **inventory[p]} for p in sorted(inventory)],
              'actual_outer_invocation': fb(ACTUAL / 'outer-invocation.json'), 'actual_outer_report': fb(outer_path),
              'outer_checks': 4834, 'inner_checks': 73100, 'actual_reader_invocations': reader_rows,
              'read_only_transport_operations': 141, 'counts': EXPECTED_COUNTS,
              'actual_job_log': fb(ACTUAL / 'job.log'), 'preserved_actual_warnings': warnings,
              'preserved_zero_job_failures': failures, 'immutable_native_reads': GIT_READS,
              'independent_semantic_review': fb(semantic_path), 'reproducer': fb(Path(__file__)),
              'new_reader_or_native_execution_by_reviewer': False, 'new_artifact_download_by_reviewer': False,
              'artifact_extracted_to_disk': False, 'remote_or_shared_git_mutation': False,
              'original_d2_donor_receipts_authenticated': True, 'original_rows_1_4_receipts_authenticated': True,
              'new_object_body_reauthentication': False, 'new_object_header_validation': False,
              'new_runtime_binary_or_release_body_rehash': False, 'full_Erdos128_proved': False,
              'registered_H2_proved': False, 'registered_stock_verdict': None, 'upstream_submission_or_merge': False,
              'scope_boundary': 'Only source-bound receipt closeout for the original D2 donor and original rows1/4. This reviewer read all bytes of the genuine hosted output ZIP in RAM and authenticated real invocations/report bindings without rerunning readers. The original254127728 receipt-ZIP bytes were processed by the pinned hosted code; they were not redownloaded or locally rehashed here. Omitted object bodies, headers and runtime binaries remain original native-run attestations, with original same-run importer metadata reconciled. No broader E128/H2, stock or upstream completion is inferred.',
              'credit': 'Original46fb and inherited mathematical/native proof authors;941d provenance/capacity work;026b receipt closeout only.'}
    path = OUT / 'actual-result-peer-review.json'
    with path.open('x') as f:
        f.write(json.dumps(report, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'status': report['status'], 'checks_passed': len(CHECKS), 'report': fb(path)}, sort_keys=True))


if __name__ == '__main__':
    main()
