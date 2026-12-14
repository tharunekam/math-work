#!/usr/bin/env python3
"""Independent source-only review of the exact E128 hosted coordinator/workflow."""
import ast
import hashlib
import json
from datetime import datetime, timezone
from pathlib import Path
import yaml

ROOT = Path(__file__).resolve().parents[1]
OUT = Path(__file__).with_name('host-controls-peer-review.json')
CHECKS = []


def bind(path):
    raw = path.read_bytes()
    return {'path': str(path), 'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(),
            'git_blob_computed': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}


def need(value, text, evidence=None):
    record = {'check': text, 'passed': bool(value)}
    if evidence is not None:
        record['evidence'] = evidence
    CHECKS.append(record)
    if not value:
        raise AssertionError(text)


def literal_assignments(tree):
    values = {}
    for node in tree.body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1:
            try:
                value = ast.literal_eval(node.value)
            except (ValueError, TypeError):
                continue
            target = node.targets[0]
            if isinstance(target, ast.Name):
                values[target.id] = value
            elif isinstance(target, ast.Tuple):
                for name, item in zip(target.elts, value, strict=True):
                    if isinstance(name, ast.Name):
                        values[name.id] = item
    return values


def main():
    need(not OUT.exists(), 'Fresh independent output; no existing review overwritten')
    driver_path = ROOT / 'controls/run_receipt_audit.py'
    workflow_path = ROOT / 'controls/prepared-workflow.yml'
    reader_path = ROOT / 'controls/authenticate_final_receipt.py'
    driver, workflow = driver_path.read_text(), workflow_path.read_text()
    need(bind(driver_path)['bytes'] == 42534 and bind(driver_path)['sha256'] ==
         '3328ac215f97037089958de52c0eb778bdbf78fcd430430b6f1d7d86db8d3a1c', 'Exact frozen coordinator source')
    need(bind(workflow_path)['bytes'] == 7692 and bind(workflow_path)['sha256'] ==
         'b57b6a76f736d29eecb161d6fea8d705fab5d75e09851807c5171e80394260d4', 'Exact frozen inert workflow source')
    need(bind(reader_path)['sha256'] == '34f2dcfb87ea464064edc963bc2344fd544d7bade9329352da359dbfb847b30b',
         'Corrected independently approved final reader unchanged')
    compile(driver, str(driver_path), 'exec')
    tree = ast.parse(driver)
    funcs = {n.name: ast.get_source_segment(driver, n) for n in tree.body if isinstance(n, (ast.FunctionDef, ast.ClassDef))}
    values = literal_assignments(tree)
    need(True, 'Coordinator syntax parses/compiles without import or execution')
    expected = {'SESSION': 'sess-20261214-0607-026b', 'SCOPE': 'd2_full_receipt_closeout_026b',
                'REPOSITORY': 'tharunekam/math-work', 'BRANCH': 'swarm/problem-Erdos128.erdos_128',
                'CLAIM': '2de3d8d7b2eaa1249388c9ccea257d42fa765ad0',
                'ARCHIVE_COMMIT': '4cc6987098a87798c8092a539febecbe2004302e',
                'ACTIVATION': '557df7a130380f9fa441082580f8239fcf2c6bf9',
                'SOURCE': 'f51b76cd5094565d00a3b5bfe40149cb6cbe7d4c',
                'SOURCE_TREE': 'f92fd0bb21e6f80529a1d83eb52ae81f64b833d5',
                'RUN': 49250059132, 'ATTEMPT': 1, 'ORIGINAL_WORKFLOW': 453243960,
                'MAX_FINAL_MEMBERS': 20000, 'MAX_FINAL_FILE': 256000000, 'MAX_FINAL_EXPANDED': 512000000}
    for key, value in expected.items():
        need(values.get(key) == value, 'Exact provenance or extraction bound: ' + key)
    for key, path in [('PLAN_PIN', ROOT / 'eligibility/plan-full-d2.json'),
                      ('SHARD_READER_PIN', ROOT / 'eligibility/receipt-only-authenticator.py'),
                      ('INDEX_PIN', ROOT / 'eligibility/original-archive-index.json')]:
        actual = bind(path)
        need(values[key] == {k: actual['git_blob_computed' if k == 'git_blob' else k]
                             for k in ('bytes', 'sha256', 'git_blob')}, 'Original exact input pin: ' + key)
    need(values['COUNTS'] == {'shards': 24, 'leaves': 1272, 'strict_compile_kernel_pairs': 1676,
         'named_axiom_reports': 11010, 'final_raw_proof_commands': 1472, 'final_fresh_pairs': 44,
         'final_named_reports': 1314, 'final_literal_contracts': 5, 'final_imported_modules': 1286,
         'final_source_modules': 1329, 'final_data_inputs': 7, 'final_object_metadata_entries': 1330},
         'Exact independently recomputed original coverage counts')

    # Inspect actual command constructors, not unrelated metadata words such as push/commit.
    git_subcommands = []
    for call in (n for n in ast.walk(tree) if isinstance(n, ast.Call)):
        if isinstance(call.func, ast.Name) and call.func.id in ('git_output', 'git_text'):
            if len(call.args) >= 4 and isinstance(call.args[3], ast.List):
                first = call.args[3].elts[0]
                need(isinstance(first, ast.Constant) and first.value in {'fetch', 'rev-parse', 'merge-base', 'show'},
                     'Read-only remote Git command constructor: ' + ast.unparse(call.args[3]))
                git_subcommands.append(first.value)
        if isinstance(call.func, ast.Attribute) and isinstance(call.func.value, ast.Name) and call.func.value.id == 'commands' and call.func.attr == 'run':
            first = call.args[0]
            if isinstance(first, ast.List) and first.elts and isinstance(first.elts[0], ast.Constant):
                if first.elts[0].value == 'git':
                    if isinstance(first.elts[3], ast.Starred):
                        need(ast.unparse(first) == "['git', '-C', str(repo), *args]" and
                             ast.get_source_segment(driver, call) in funcs['git_output'],
                             'Only reviewed Git-output helper forwards the statically inspected argv')
                    else:
                        need(isinstance(first.elts[3], ast.Constant) and first.elts[3].value == 'show',
                             'Direct Git body materialization command is show only')
                elif first.elts[0].value == 'gh':
                    atoms = [n.value for n in first.elts if isinstance(n, ast.Constant)]
                    need(atoms[:2] == ['gh', 'api'] and not any(x in atoms for x in ['-X', '--method', '-f', '-F', '--field', '--raw-field']),
                         'Actual REST constructor uses GET metadata only without write fields')
                else:
                    need(False, 'Unexpected direct command executable')
        if isinstance(call.func, ast.Attribute) and isinstance(call.func.value, ast.Name) and call.func.value.id == 'subprocess':
            need(call.func.attr == 'Popen' and not any(k.arg == 'shell' and ast.literal_eval(k.value) for k in call.keywords),
                 'Subprocess constructor uses argv and no shell')
    need(set(git_subcommands) == {'fetch', 'rev-parse', 'merge-base', 'show'},
         'No remote ref mutation, commit, push, merge or proof command is constructed', git_subcommands)
    need('"-I"' in funcs['authenticate'] and 'receipt-only-authenticator.py' in funcs['authenticate'] and
         'authenticate_final_receipt.py' in funcs['authenticate'] and '"--require-pass"' in funcs['authenticate'],
         'Only isolated shard/final Python reader invocations are constructed')
    need('GH_TOKEN' not in funcs['invoke_reader'] and 'env=clean_environment()' in funcs['invoke_reader'] and
         'if api:' in funcs['clean_environment'], 'Read-only API credential is excluded from reader subprocess environment')
    need('start_new_session=True' in funcs['Commands'] and 'os.killpg' in funcs['Commands'] and
         'start_new_session=True' in funcs['invoke_reader'] and 'os.killpg' in funcs['invoke_reader'],
         'Both command wrappers bound time/output and kill their own process groups on limits')
    need('"argv": argv' in funcs['invoke_reader'] and '"exit_code": exit_code' in funcs['invoke_reader'] and
         '"stdout": output_binding(output, stdout)' in funcs['invoke_reader'] and
         '"stderr": output_binding(output, stderr)' in funcs['invoke_reader'] and
         funcs['invoke_reader'].index('json_new(invocation, record)') < funcs['invoke_reader'].index('need(launch_error is None'),
         'Reader argv/exit/streams and available report are saved before success is required')
    need('exit_code == 0 and report.exists()' in funcs['invoke_reader'] and 'stderr.stat().st_size == 0' in funcs['invoke_reader'],
         'Each original shard/final invocation requires real zero exit and empty stderr')
    need('data["strict_proof_authentication"]["strict_compile_kernel_pairs"] == 68' in funcs['authenticate'] and
         'data["strict_proof_authentication"]["named_axiom_targets"] == 404' in funcs['authenticate'],
         'Coordinator uses the actual original nested shard report count schema')
    need('len(expected_controls) == 23' in funcs['authenticate'] and
         funcs['authenticate'].index('for number, row in enumerate(expected_controls):') < funcs['authenticate'].index('for role in ROLES:'),
         'Complete original 21-file parser closure plus two materialization records is hash pinned before any shard reader starts')
    need('work / "control"' in funcs['authenticate'] and 'work / "shards" / role / "extracted"' in funcs['authenticate'] and
         'work / "final/extracted"' in funcs['authenticate'], 'Executable original Git parsers and extracted receipt code have separate roots')
    need('row["path"]' in funcs['git_file'] or 'commit + ":" + path' in funcs['git_file'],
         'Materialization uses immutable Git tree membership and body identity')
    need('object_id == expected["git_blob"]' in funcs['git_file'] and 'file_binding(target) == expected' in funcs['git_file'],
         'Every materialized source/control/archive verifies Git path object and full body digest')
    need('len(rows) == 25' in funcs['validate_metadata'] and '254127728' in funcs['validate_metadata'] and
         'artifacts["total_count"] == len(artifacts["artifacts"]) == 50' in funcs['validate_metadata'] and
         'jobs["total_count"] == len(jobs["jobs"]) == 26' in funcs['validate_metadata'],
         'Original 25 durable receipt ZIPs, 50 artifact metadata records and all 26 jobs are exhaustively bound')
    need('for role in ROLES + ["final"]:' in funcs['authenticate'] and 'ARCHIVE_COMMIT, row["path"], row' in funcs['authenticate'],
         'All 25 original ZIPs come from the immutable durable archive commit; no new object ZIP is fetched')
    need(funcs['safe_final_extract'].index('for info in infos:\n            count = 0') < funcs['safe_final_extract'].index('destination.mkdir'),
         'Whole final ZIP path/size/CRC preflight precedes extraction writes')
    need('with z.open(info) as source:' in funcs['safe_final_extract'] and 'total <= MAX_FINAL_EXPANDED' in funcs['safe_final_extract'],
         'Final ZIP is streamed with explicit member/expanded bounds')
    need('active_ownership(commands, repo, work, output, "start"' in funcs['authenticate'] and
         'active_ownership(commands, repo, work, output, "finish"' in funcs['authenticate'] and
         funcs['authenticate'].index('state["ownership_finish"]') < funcs['authenticate'].index('state.update(status=COMPLETE_STATUS'),
         'Fresh same-scope ownership is required before and after authentication, before completion')
    need('latest["owner"] == SESSION' in funcs['latest_scope_record'] and 'found[-1]' in funcs['latest_scope_record'] and
         'cells[0] == SCOPE' in funcs['latest_scope_record'], 'Latest explicit task-bound owner record controls authorization; incidental prose is not ownership')
    need('"claim": {"path": CLAIM_PATH, **file_binding(claim)}' in funcs['active_ownership'] and
         '"ledger": {"path": "SWARM_STATE.md", **file_binding(ledger)}' in funcs['active_ownership'],
         'Ownership record paths match original repository paths expected by the outer reader')
    need('"complete": False' in funcs['main'] and 'state.update(status=FAILED_STATUS, complete=False)' in funcs['main'] and
         'code = 1' in funcs['main'] and 'return code' in funcs['main'], 'Any coordinator exception preserves failure and returns nonzero')
    need('args.output.is_relative_to(args.work)' in funcs['main'] and 'args.work.is_relative_to(args.repository)' in funcs['main'],
         'Work and uploaded-output roots must be fresh, disjoint and outside the checkout')
    need('source_commit + ":" + manifest_repo_path' in funcs['authenticate'] and
         'source_manifest == manifest_raw' in funcs['authenticate'] and
         'rendered == actual_workflow' in funcs['authenticate'],
         'Actual source manifest/driver/workflow are bound to the immutable source packet and activation')

    # BaseLoader deliberately treats YAML keys and booleans as strings.
    y = yaml.load(workflow, Loader=yaml.BaseLoader)
    need(y['on'] == {'push': {'branches': ['swarm/problem-Erdos128.erdos_128'],
                            'paths': ['.github/workflows/erdos128-d2-receipt-closeout-session-026b.yml']}},
         'Only the exact owned activation path on the exact swarm branch triggers this job')
    need(y['permissions'] == {'contents': 'read', 'actions': 'read'}, 'Workflow grants only read contents/actions permissions')
    need(y['concurrency'] == {'group': 'e128-d2-receipt-closeout-026b', 'cancel-in-progress': 'false'},
         'One non-cancelling owned workflow concurrency group')
    need(set(y['jobs']) == {'receipt-audit'}, 'One hosted audit job, no proof or publishing job')
    job = y['jobs']['receipt-audit']
    need(job['runs-on'] == 'ubuntu-24.04' and job['timeout-minutes'] == '90', 'Bounded Linux receipt-only job')
    need(workflow.count('@@SOURCE_PACKET_COMMIT@@') == workflow.count('@@SOURCE_MANIFEST_SHA256@@') == 1,
         'Exactly two inert activation substitutions')
    need(job['env']['SOURCE_PACKET_COMMIT'] == '@@SOURCE_PACKET_COMMIT@@' and
         job['env']['SOURCE_MANIFEST_SHA256'] == '@@SOURCE_MANIFEST_SHA256@@', 'Source packet and manifest placeholders remain inert')
    steps = job['steps']
    need(len(steps) == 5, 'Exact checkout, source guard, receipt audit, failure preservation and upload step layout')
    need(steps[0]['uses'] == 'actions/checkout@11d5960a326750d5838078e36cf38b85af677262' and
         steps[0]['with']['ref'] == '${{ github.sha }}' and steps[0]['with']['persist-credentials'] == 'false' and
         steps[0]['with']['fetch-depth'] == '1' and 'filter' not in steps[0]['with'],
         'Exact activation checkout/action pin; credentials not persisted; sparse selection is active')
    need(steps[0]['with']['sparse-checkout'].splitlines() == [
         '/verification/erdos128/session-026b/d2-closeout/',
         '/.github/workflows/erdos128-d2-receipt-closeout-session-026b.yml', '/SWARM_STATE.md'],
         'Checkout is restricted to owned packet, activation and ledger')
    need(steps[1]['id'] == 'source_guard' and steps[2]['id'] == 'receipt_audit', 'Actual step outcomes have fixed IDs')
    guard = steps[1]['run']
    need('python3 -I -' in guard and 'hashlib.sha256(raw).hexdigest() != expected' in guard and
         'Coordinator differs from reviewed immutable bytes' in guard and 'object_pairs_hook=unique' in guard,
         'Workflow validates manifest, duplicate-key-free driver row and all driver body pins before executing it')
    need(steps[2]['env'] == {'GH_TOKEN': '${{ github.token }}'} and
         'python3 -I "$PACKET/controls/run_receipt_audit.py"' in steps[2]['run'] and
         '--source-commit "$SOURCE_PACKET_COMMIT"' in steps[2]['run'] and
         '--manifest-sha256 "$SOURCE_MANIFEST_SHA256"' in steps[2]['run'],
         'Coordinator invocation uses exact immutable bindings and isolated Python')
    failure = steps[3]
    need(failure['if'] == 'always()' and failure['env'] == {
         'SOURCE_GUARD_OUTCOME': '${{ steps.source_guard.outcome }}',
         'RECEIPT_AUDIT_OUTCOME': '${{ steps.receipt_audit.outcome }}'},
         'Failure preservation runs on real setup/coordinator outcomes')
    failure_source = failure['run'].split("<<'PY'\n", 1)[1].rsplit('\nPY', 1)[0]
    compile(failure_source, '<workflow-failure-preservation>', 'exec')
    guard_source = guard.split("<<'PY'\n", 1)[1].rsplit('\nPY', 1)[0]
    compile(guard_source, '<workflow-source-guard>', 'exec')
    need(True, 'Both embedded Python guards compile without execution')
    need("'complete': False" in failure_source and "'status': 'FAILED_ORIGINAL_D2_RECEIPT_AUDIT'" in failure_source and
         "== 'success':" in failure_source and 'raise SystemExit(0)' in failure_source,
         'Fallback only emits failed scope; genuine successful coordinator output remains untouched')
    need("with path.open('x')" in failure_source and "if not (output / 'failure.json').exists():" in failure_source and
         "if not (output / 'audit-summary.json').exists():" in failure_source and
         "coordinator-output-manifest-before-workflow-failure.json" in failure_source,
         'Fallback retains prior reports/streams and renames any prior manifest before emitting a failed inventory')
    need('continue-on-error' not in workflow and steps[4]['if'] == 'always()',
         'No failure is masked; upload runs for the genuine prefix')
    need(steps[4]['uses'] == 'actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02' and
         steps[4]['with']['path'] == '${{ env.AUDIT_OUTPUT }}' and
         steps[4]['with']['if-no-files-found'] == 'error' and steps[4]['with']['include-hidden-files'] == 'true',
         'Pinned upload retains only the complete audit output; missing evidence is an error')

    reader_review = OUT.with_name('final-reader-peer-review.json')
    need(bind(reader_review)['sha256'] == 'b167070ff4e5d2acb711161fd985e419e75d1c29bb31dfc15dab843ba0a0edc2',
         'Independent exact final-reader review remains bound')
    report = {'schema_version': 1, 'session_id': values['SESSION'], 'scope': values['SCOPE'],
              'created_at_utc': datetime.now(timezone.utc).isoformat(),
              'status': 'SOURCE_ONLY_E128_HOST_CONTROLS_REVIEW_PASS',
              'driver': bind(driver_path), 'workflow': bind(workflow_path), 'final_reader': bind(reader_path),
              'final_reader_review': bind(reader_review), 'reproducer': bind(Path(__file__)),
              'checks_passed': len(CHECKS), 'checks_failed': 0, 'checks': CHECKS,
              'blocking_findings': [], 'parent_can_freeze_exact_driver_and_workflow': True,
              'final_source_manifest_and_actual_activation_readback_still_required': True,
              'actual_hosted_receipt_acceptance_inferred': False,
              'limitations': ['This is static control review, not a native, artifact or reader invocation.',
                              'The 25 durable original ZIP bodies must still be materialized and authenticated in the single hosted job.',
                              'Final actual acceptance additionally requires reviewed outer-reader authentication against terminal metadata and complete output bytes.',
                              'Omitted original object bodies/headers and runtime binaries are not newly authenticated; no full E128, registered H2, stock or upstream result is inferred.'],
              'manual_source_review': [
                  'Read complete driver and workflow. The coordinator records every real shard/final reader argv, exit, streams and report; all are immutable Git bytes before use.',
                  'No archive code is imported. Fresh work/control is materialized from the exact original 21-file closure, separate from all extracted receipts.',
                  'Initial/current ownership JSON and latest structural same-scope ledger status are checked before and after work, with original repository paths in records.',
                  'The expected 25 receipt archives are reconstructed directly from the immutable archive commit and matched to current authoritative REST identities; no object archive is newly fetched.',
                  'All statuses remain failed until complete original reader acceptance, source stability and final ownership checks pass.',
                  'The setup/interruption fallback does not overwrite existing reports or infer completion; job-level failure remains visible.'
              ],
              'new_lean_or_kernel_execution': False, 'original_or_new_reader_executed_by_reviewer': False,
              'original_archive_downloaded_by_reviewer': False, 'remote_or_shared_git_mutation': False}
    OUT.write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'status': report['status'], 'checks_passed': len(CHECKS), 'report': bind(OUT)}, sort_keys=True))


if __name__ == '__main__':
    main()
