#!/usr/bin/env python3
"""Review the exact E128 source manifest and pre-activation claim without execution."""
from pathlib import Path
import hashlib
import json
from datetime import datetime, timezone

ROOT = Path(__file__).resolve().parents[1]
BASE = 'verification/erdos128/session-026b/d2-closeout'
CHECKS = []


def binding(path):
    data = path.read_bytes()
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()}


def need(condition, message, evidence=None):
    row = {'check': message, 'passed': bool(condition)}
    if evidence is not None:
        row['evidence'] = evidence
    CHECKS.append(row)
    if not condition:
        raise AssertionError(message)


def load(path):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                raise ValueError('Duplicate JSON key: ' + key)
            result[key] = value
        return result
    return json.loads(path.read_bytes(), object_pairs_hook=unique)


def main():
    output = Path(__file__).with_name('manifest-source-review.json')
    need(not output.exists(), 'New independent review, no overwrite')
    mp = ROOT / 'source-control-manifest.json'
    cp = ROOT / 'publication/source-freeze-claim.json'
    op = ROOT / 'review-audit-prs/original-claim-2de3d8d7.json'
    manifest, claim, original = load(mp), load(cp), load(op)
    need(binding(mp) == {'bytes': 9200, 'sha256': '4d7eb5f14a838fc57d5f0e2a45c611d9f96934e812cf6061329545831c95b1ac',
                        'git_blob': hashlib.sha1(b'blob 9200\0' + mp.read_bytes()).hexdigest()}, 'Exact prepared source-manifest bytes')
    need(binding(cp) == {'bytes': 5563, 'sha256': '436be9fb5200001522bf054d72dd8f5beaf2713f7851fb3127505f3ffe2b5738',
                        'git_blob': 'f961e2a047015d3a533b741deecfecbb1f3d8371'}, 'Exact prepared claim bytes')
    need(binding(op) == {'bytes': 4810, 'sha256': 'b57939b0f1b06020053074f2120ad222b12827779310be4dc206d2c98f7695ee',
                        'git_blob': '570cdba045179af342f5b05e4daef6d64c0703a0'}, 'Exact original claim read cache-only from immutable2de3d8d7 Git path')
    for key, value in original.items():
        need(key in claim and claim[key] == value, 'Original claim field preserved unchanged: ' + key)
    added = sorted(set(claim) - set(original))
    need(added == sorted(['final_reader_sha256', 'focused_host_checks', 'focused_offline_tests',
         'host_driver_sha256', 'hosted_audit_activated', 'hosted_audit_prepared',
         'independent_final_reader_checks', 'independent_host_source_checks', 'last_checkpoint_utc',
         'original_proof_or_parser_changed', 'outer_reader_sha256', 'prepared_workflow_sha256', 'source_checkpoint']),
         'Only review/checkpoint metadata added to original claim', added)
    need(claim['status'] == 'CLAIMED_RECEIPT_ENGINEERING' and claim['current_acceptance'] is False and
         claim['remaining_receipt_obligations'] == 3, 'Exactly three receipt obligations remain claimed; acceptance is still false')
    need(claim['adopted_original_scopes'] == ['d2_literal_core_two_fifths_46fb', 'd2_rows_one_four_46fb'],
         'Only the two original D2 scopes are adopted')
    need(claim['preserved_scopes'] == ['d0_full_original_donor_46fb', 'fin10_geometry_closure_3kmy',
         'fin10_sparse_half_endpoint_3kmy', 'fin10_59_support_lift_3kmy'], 'Original D0 and active geometry scopes are preserved')
    need(claim['owned_paths'] == [BASE + '/', '.github/workflows/erdos128-d2-receipt-closeout-session-026b.yml'],
         'Owned files remain restricted to receipt packet and separate workflow')
    need(claim['permissions'] == {'contents': 'read', 'actions': 'read'}, 'No new write permissions')
    for field in ('new_lean_or_kernel_job', 'source_and_original_parser_changes', 'original_proof_or_parser_changed',
                  'full_Erdos128_proved', 'registered_H2_proved', 'hosted_audit_activated'):
        need(claim[field] is False, 'False pre-activation/scope flag retained: ' + field)
    need(claim['publication'] is None and claim['stock_verdict'] is None,
         'No publication, stock verdict or claimed upstream acceptance')
    need(claim['hosted_audit_prepared'] is True and claim['source_checkpoint'] == 'INERT_REVIEWED_RECEIPT_AUDIT_FROZEN',
         'Prepared state remains inert until separate activation')

    need(manifest['schema_version'] == 1 and manifest['session_id'] == 'sess-20261214-0607-026b' and
         manifest['scope'] == claim['scope'] == 'd2_full_receipt_closeout_026b' and
         manifest['claim_commit'] == '2de3d8d7b2eaa1249388c9ccea257d42fa765ad0' and
         manifest['repository'] == 'tharunekam/math-work' and manifest['branch'] == claim['branch'],
         'Manifest identity and current claim agree exactly')
    need(manifest['ownership_claim'] == {'path': BASE + '/claim.json', **binding(cp)},
         'Manifest pins the exact prepared claim body and canonical repository path')
    expected_files = {
        'archive_index': ('original/archive-index.json', ROOT / 'eligibility/original-archive-index.json'),
        'driver': ('controls/run_receipt_audit.py', ROOT / 'controls/run_receipt_audit.py'),
        'final_reader': ('controls/authenticate_final_receipt.py', ROOT / 'controls/authenticate_final_receipt.py'),
        'outer_reader': ('controls/authenticate_audit_output.py', ROOT / 'controls/authenticate_audit_output.py'),
        'plan': ('original/full-d2-plan.json', ROOT / 'eligibility/plan-full-d2.json'),
        'shard_reader': ('original/receipt-only-authenticator.py', ROOT / 'eligibility/receipt-only-authenticator.py')}
    roles = {row['role']: row for row in manifest['source_files']}
    need(len(manifest['source_files']) == len(roles) == 6 and set(roles) == set(expected_files),
         'Exactly six unique source roles and no additional executable or proof role')
    for name, (relative, local) in expected_files.items():
        need(roles[name] == {'role': name, 'path': BASE + '/' + relative, **binding(local)},
             'Exact role path and full byte/Git bindings: ' + name)
    need(len({row['path'] for row in roles.values()}) == 6, 'No duplicate or colliding role paths')
    need(roles['driver']['sha256'] == claim['host_driver_sha256'] == '3328ac215f97037089958de52c0eb778bdbf78fcd430430b6f1d7d86db8d3a1c',
         'Manifest and claim use independently approved coordinator bytes')
    need(roles['final_reader']['sha256'] == claim['final_reader_sha256'] == '34f2dcfb87ea464064edc963bc2344fd544d7bade9329352da359dbfb847b30b',
         'Manifest and claim use independently approved corrected final reader')
    need(roles['outer_reader']['sha256'] == claim['outer_reader_sha256'] == '8c5904c831f1ea0a5540a6bbf59047e130cc8cf557d63849c4c2c46e630b4fe9' and
         roles['outer_reader']['bytes'] == 42624, 'Manifest and claim bind the final outer-reader candidate reviewed separately by audit_index')
    template = ROOT / 'controls/prepared-workflow.yml'
    need(binding(template)['sha256'] == claim['prepared_workflow_sha256'] ==
         'b57b6a76f736d29eecb161d6fea8d705fab5d75e09851807c5171e80394260d4',
         'Claim binds exact approved inert workflow template')
    workflow = template.read_text()
    need(workflow.count('@@SOURCE_PACKET_COMMIT@@') == workflow.count('@@SOURCE_MANIFEST_SHA256@@') == 1,
         'Both immutable activation placeholders remain unreplaced')

    pp = ROOT / 'eligibility/plan-full-d2.json'
    plan = load(pp)
    original_controls = plan['harness_files'] + plan['adapter_files'] + [plan['source_materialization'][k] for k in ('request', 'commit_payload')]
    need(len(original_controls) == 23 and len({row['path'] for row in original_controls}) == 23 and
         manifest['original_controls'] == original_controls, 'All23 original controls are preserved in exact frozen plan order')
    for index, row in enumerate(original_controls):
        need(manifest['original_controls'][index] == row, 'Original control metadata unchanged: ' + row['path'])
    need(manifest['original_plan'] == {'commit': '557df7a130380f9fa441082580f8239fcf2c6bf9',
         'path': 'verification/erdos128/session-46fb/shards/full-d2/plans/full-d2.json', **binding(pp)},
         'Original plan path/commit/body provenance remains exact')
    ip = ROOT / 'eligibility/original-archive-index.json'
    need(manifest['original_archive_index'] == {'commit': '4cc6987098a87798c8092a539febecbe2004302e',
         'path': 'verification/erdos128/session-46fb/shards/full-d2/receipts/49250059132-1/archive-index.json', **binding(ip)},
         'Original durable archive index path/commit/body provenance remains exact')
    for field in ('new_lean_or_kernel_execution', 'new_object_body_reauthentication', 'full_Erdos128_proved', 'registered_H2_proved'):
        need(manifest[field] is False, 'Manifest retains explicit negative scope: ' + field)
    need(manifest['stock_verdict'] is None, 'Manifest has no stock acceptance')
    need(claim['expected_counts'] == {'final_named_reports': 1314, 'final_new_pairs': 44,
         'final_same_run_imported_modules': 1286, 'named_axiom_reports': 11010, 'strict_compile_kernel_pairs': 1676},
         'Expected original coverage counts remain unchanged')
    reviews = [ROOT / 'review-audit-prs/final-reader-peer-review.json', ROOT / 'review-audit-prs/host-controls-peer-review.json',
               ROOT / 'review-audit-prs/host-focused-evidence-binding.json']
    for path, sha in zip(reviews, ['b167070ff4e5d2acb711161fd985e419e75d1c29bb31dfc15dab843ba0a0edc2',
                                 'dc22fbbd8efa04333537fca834e8e2d5dddbdf40b8cb0ad4b1dbf9868a6d97cd',
                                 '13d9eb85604c92b7c502ba4503b64ad43651bb229b5dcdfa0a796a01c23bb862'], strict=True):
        need(binding(path)['sha256'] == sha, 'Independent prior approval is unchanged: ' + path.name)
    report = {'schema_version': 1, 'session_id': 'sess-20261214-0607-026b', 'scope': claim['scope'],
              'status': 'SOURCE_ONLY_E128_FINAL_MANIFEST_CLAIM_REVIEW_PASS',
              'created_at_utc': datetime.now(timezone.utc).isoformat(),
              'manifest': {'path': str(mp), **binding(mp)}, 'claim': {'path': str(cp), **binding(cp)},
              'original_claim': {'path': str(op), **binding(op)}, 'prepared_workflow': {'path': str(template), **binding(template)},
              'source_roles': manifest['source_files'], 'original_control_count': 23,
              'claim_original_fields_changed': [], 'claim_added_review_fields': added,
              'checks_passed': len(CHECKS), 'checks_failed': 0, 'checks': CHECKS,
              'blocking_findings': [], 'parent_can_freeze_exact_manifest_and_claim': True,
              'outer_reader_semantic_review': 'Separate audit_index review; this report verifies its exact manifest/body/claim bindings only.',
              'historical_count_note': 'focused_offline_tests=25 retains the initial reader milestone count; the later preserved guard suite has34 cases and the focused host suite has57. This field is not treated as the current comprehensive test total or proof acceptance.',
              'source_commit_and_activation_readback_still_required': True,
              'current_acceptance': False, 'hosted_audit_activated': False,
              'new_reader_or_original_parser_execution_by_reviewer': False,
              'new_lean_or_kernel_execution': False, 'original_receipt_downloaded_by_reviewer': False,
              'new_object_body_reauthentication': False, 'remote_or_shared_git_mutation': False,
              'reviewer_git_read': 'One cache-only git show of original immutable claim path using GIT_NO_LAZY_FETCH=1, GIT_OPTIONAL_LOCKS=0 and GIT_TERMINAL_PROMPT=0; exit0 and empty stderr. No fetch or refs modified.',
              'reproducer': {'path': str(Path(__file__)), **binding(Path(__file__))}}
    with output.open('x') as stream:
        stream.write(json.dumps(report, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'status': report['status'], 'checks_passed': len(CHECKS), 'report': {'path': str(output), **binding(output)}}, sort_keys=True))


if __name__ == '__main__':
    main()
