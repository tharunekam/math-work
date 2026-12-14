#!/usr/bin/env python3
"""Independent static review of the exact E128 receipt consumer; no reader imports."""
import ast
import hashlib
import json
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = Path(__file__).with_name("final-reader-peer-review.json")
CHECKS = []


def bind(path):
    raw = path.read_bytes()
    return {"path": str(path), "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob_computed": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def need(value, description, evidence=None):
    row = {"description": description, "passed": bool(value)}
    if evidence is not None:
        row["evidence"] = evidence
    CHECKS.append(row)
    if not value:
        raise AssertionError(description)


def read_json(path):
    return json.loads(path.read_bytes())


def functions(source):
    tree = ast.parse(source)
    return {n.name: ast.get_source_segment(source, n) for n in tree.body
            if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef))}


def constant_values(source):
    values = {}
    for node in ast.parse(source).body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            try:
                values[node.targets[0].id] = ast.literal_eval(node.value)
            except (ValueError, TypeError):
                pass
        elif isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Tuple):
            try:
                literal = ast.literal_eval(node.value)
                for name, value in zip(node.targets[0].elts, literal, strict=True):
                    if isinstance(name, ast.Name):
                        values[name.id] = value
            except (ValueError, TypeError):
                pass
    return values


def direct_report_keys(node):
    return {n.slice.value for n in ast.walk(node)
            if isinstance(n, ast.Subscript) and isinstance(n.value, ast.Name)
            and n.value.id == "report" and isinstance(n.slice, ast.Constant)
            and isinstance(n.slice.value, str)}


def main():
    need(not OUT.exists(), "New independent report; no previous report overwritten")
    reader_path = ROOT / "controls/authenticate_final_receipt.py"
    reader = reader_path.read_text()
    previous_path = ROOT / "review/frozen-v2/authenticate_final_receipt.py"
    previous = previous_path.read_text()
    initial_path = ROOT / "review/frozen-v1/authenticate_final_receipt.py"
    initial = initial_path.read_text()
    need(bind(reader_path)["sha256"] == "34f2dcfb87ea464064edc963bc2344fd544d7bade9329352da359dbfb847b30b" and
         bind(reader_path)["bytes"] == 43225, "Exact corrected reader frozen bytes")
    need(bind(previous_path)["sha256"] == "02141424e46b0b89b7f1204530a73f072a5ed35687e0fb9cef70107e2dfb4841",
         "Exact preserved three-guard reader")
    need(bind(initial_path)["sha256"] == "d88ef224922b3e6eba4ce1adc931265ef6407f3e5530e1b0c6c64493baef09f5",
         "Exact preserved initial reader")
    compile(reader, str(reader_path), "exec")
    need(True, "Corrected source syntax parses and compiles without executing or importing it")

    inverse = reader
    for name in ("strict_compile_kernel_pairs", "named_axiom_targets"):
        old = 'report["strict_proof_authentication"]["' + name + '"]'
        new = 'report["' + name + '"]'
        need(inverse.count(old) == 1, "Exactly one corrected nested producer access: " + name)
        inverse = inverse.replace(old, new)
    wrapped = 'report["strict_compile_kernel_pairs"] == 68 and\n                      report["named_axiom_targets"] == 404,'
    need(inverse.count(wrapped) == 1, "Only the corrected count predicate was wrapped to two lines")
    inverse = inverse.replace(wrapped, 'report["strict_compile_kernel_pairs"] == 68 and report["named_axiom_targets"] == 404,')
    need(inverse == previous, "Only two producer-schema accesses and their line wrapping changed after the 34-case tested version")

    fp, fi, ff = functions(previous), functions(initial), functions(reader)
    restored = previous
    for name in ("import_tree_scope", "code_origin_scope"):
        block = fp[name] + "\n\n\n"
        need(restored.count(block) == 1, "One explicit new guard function: " + name)
        restored = restored.replace(block, "")
    line = '    import_tree_scope(adapter, harness, [root / r["path"] for r in rows if r["path"].endswith(".py")], audit)\n'
    need(restored.count(line) == 1, "One pre-import inventory guard call")
    restored = restored.replace(line, "")
    origin = ('    audit.stage = "separate Git code and receipt evidence roots"\n'
              '    code_origin_scope(args.control_root, args.receipt, audit)\n')
    need(restored.count(origin) == 1, "One pre-import code-origin guard call")
    restored = restored.replace(origin, "")
    crc_new = ('                audit.require(kind in (0, stat.S_IFDIR) and info.file_size == 0 and info.CRC == 0,\n'
               '                              "Empty directory ZIP member and CRC: " + name)')
    crc_old = ('                audit.require(kind in (0, stat.S_IFDIR) and info.file_size == 0, "Directory ZIP member: " + name)')
    need(restored.count(crc_new) == 1, "One empty-directory CRC guard")
    restored = restored.replace(crc_new, crc_old)
    need(restored == initial, "Exact inverse of three source-origin/transport guards restores entire initial reader")
    changed = sorted(name for name in fi if name not in ff or fi[name] != ff[name])
    need(changed == ["authenticate", "pinned_controls", "shard_report_and_union", "zip_inventory"],
         "Only four intended consumer functions changed from initial source", changed)
    for name in sorted(set(fi) - set(changed)):
        need(fi[name] == ff[name], "Original consumer function body preserved: " + name)
    need(all(fp[n] == ff[n] for n in fp if n != "shard_report_and_union"),
         "Every function exercised by the original 34-case metadata/transport/refusal suite remains byte-identical")

    producer_path = ROOT / "eligibility/receipt-only-authenticator.py"
    producer = producer_path.read_text()
    need(bind(producer_path)["sha256"] == "fcb55466f692ab453399a4f57ca08eddbd7c86385f9818d12d8d77f6e61bb571" and
         bind(producer_path)["git_blob_computed"] == "0c0701aee264452fd47730e7698c1b79136daef2",
         "Exact unchanged original shard report producer")
    report_assignments = [n for n in ast.walk(ast.parse(producer)) if isinstance(n, ast.Assign)
                          and any(isinstance(t, ast.Name) and t.id == "report" for t in n.targets)]
    need(len(report_assignments) == 1 and isinstance(report_assignments[0].value, ast.Dict),
         "Original producer has one literal report schema")
    producer_keys = {ast.literal_eval(k) for k in report_assignments[0].value.keys}
    old_node = next(n for n in ast.parse(previous).body if isinstance(n, ast.FunctionDef) and n.name == "shard_report_and_union")
    new_node = next(n for n in ast.parse(reader).body if isinstance(n, ast.FunctionDef) and n.name == "shard_report_and_union")
    need(direct_report_keys(old_node) - producer_keys == {"strict_compile_kernel_pairs", "named_axiom_targets"},
         "Preserved prior mismatch is exactly the two absent top-level fields")
    need(not (direct_report_keys(new_node) - producer_keys),
         "Every corrected direct shard-report field exists in the original producer")
    for field in ("strict_compile_kernel_pairs", "named_axiom_targets"):
        need('checked["' + field + '"]' in producer and
             'report["strict_proof_authentication"]["' + field + '"]' in ff["shard_report_and_union"],
             "Original checked object and corrected nested field agree: " + field)

    freeze = read_json(ROOT / "review/reader-freeze-corrected.json")
    plan_path = ROOT / "eligibility/plan-full-d2.json"
    plan = read_json(plan_path)
    need(bind(plan_path)["sha256"] == "ba1646ba52be9932e228d96f3fbf904af268d1d9c1cb90b33037f8cb4a9d38d4",
         "Exact original full plan")
    need(freeze["original_control_rows"] == plan["harness_files"] + plan["adapter_files"] and
         len(freeze["original_control_rows"]) == 21, "Complete original 21-file parser closure frozen unchanged")
    need(freeze["extra_materialization_controls"] == [plan["source_materialization"][k] for k in ("request", "commit_payload")],
         "Both original materialization control inputs remain bound")
    values = constant_values(reader)
    expected = {"RUN": 49250059132, "ATTEMPT": 1, "WORKFLOW": 453243960,
                "ACTIVATION": "557df7a130380f9fa441082580f8239fcf2c6bf9",
                "SOURCE": "f51b76cd5094565d00a3b5bfe40149cb6cbe7d4c",
                "TREE": "f92fd0bb21e6f80529a1d83eb52ae81f64b833d5",
                "MAX_MEMBERS": 20000, "MAX_MEMBER_BYTES": 256000000, "MAX_EXPANDED_BYTES": 512000000}
    for name, value in expected.items():
        need(values.get(name) == value, "Exact original identity/bound: " + name)
    need(values["PLAN_BINDING"] == {k: bind(plan_path)["git_blob_computed" if k == "git_blob" else k]
                                   for k in ("bytes", "sha256", "git_blob")}, "Reader plan binding equals exact bytes")
    for key, local in (("ASSEMBLY_REQUEST_BINDING", "assembly-request.json"),
                       ("CONTRACT_BINDING", "E128Expected46fb.lean"),
                       ("BUNDLES_BINDING", "bundles.py"),
                       ("SHARD_READER_BINDING", "receipt-only-authenticator.py")):
        actual = bind(ROOT / "eligibility" / local)
        need(values[key] == {k: actual["git_blob_computed" if k == "git_blob" else k]
                             for k in ("bytes", "sha256", "git_blob")}, "Exact independent input binding: " + key)

    # Verify calls and their boundaries by AST; do not import the reviewed code.
    auth_tree = ast.parse(ff["authenticate"])
    delegated = [(n.func.attr, [ast.unparse(a) for a in n.args], {k.arg: ast.unparse(k.value) for k in n.keywords})
                 for n in ast.walk(auth_tree) if isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute)
                 and isinstance(n.func.value, ast.Name) and n.func.value.id == "b"
                 and n.func.attr.startswith("authenticate_")]
    need(delegated == [
        ("authenticate_proof", ["receipt / 'proof'", "plan", "plan['assembly']", "IDENTITY"], {"assembly": "True"}),
        ("authenticate_environment", ["receipt / 'environment'", "runtime"], {}),
        ("authenticate_materialization", ["receipt / 'source-materialization'", "plan", "IDENTITY"], {})],
        "Calls exactly the original final proof/runtime/materialization validators; no object-body parameter", delegated)
    imports = [n.module for n in ast.walk(ast.parse(reader)) if isinstance(n, ast.ImportFrom)]
    imports += [a.name for n in ast.walk(ast.parse(reader)) if isinstance(n, ast.Import) for a in n.names]
    need(not any(n and n.split('.')[0] in {'subprocess', 'socket', 'urllib', 'requests', 'http'} for n in imports),
         "Reader itself has no subprocess or network imports", imports)
    need('sys.flags.isolated == 1' in ff['pinned_controls'] and
         ff['pinned_controls'].index('import_tree_scope(') < ff['pinned_controls'].index('importlib.import_module('),
         "Isolation and complete import inventory are checked before original parser import")
    need(ff['authenticate'].index('code_origin_scope(') < ff['authenticate'].index('pinned_controls('),
         "Archived control directory cannot be used as executable parser origin")
    need('objects_root=' not in ff['authenticate'] and 'MemoryEvidence' not in reader,
         "No hidden new object-body execution or validator path")

    tests_path = ROOT / "review/final-reader-focused-tests-final.json"
    tests = read_json(tests_path)
    need(bind(tests_path)["sha256"] == "7612252d5cbcf7e718a71ce370e76d0a903eceea48038e89f961bf08adc1983d" and
         tests['passed'] == 34 and tests['failed'] == 0 and all(x['passed'] for x in tests['cases']),
         "Exact preserved 34-case tests passed on their honestly identified predecessor")
    need(tests['reader']['sha256'] == bind(previous_path)['sha256'],
         "Test provenance identifies the tested predecessor, not the unexecuted corrected reader")
    for row in freeze['review_files']:
        path = ROOT.parent / row['path']
        actual = bind(path)
        need(all(actual['git_blob_computed' if k == 'git_blob' else k] == row[k]
                 for k in ('bytes', 'sha256', 'git_blob')), "Frozen supporting evidence bytes: " + path.name)
    foundation_path = ROOT / 'review-audit-prs/original-contract-and-plan-review.json'
    need(bind(foundation_path)['sha256'] == '1dc5c24d90d30c1267bd6d42b79812b3526de701c60ec24b4f471ddf58b6cb29',
         'Independent earlier five-literal-contract and original count review remains unchanged')

    reviewed_semantics = [
        {"topic": "Original proof semantics", "assessment": "The complete original bundles.py validator is hash pinned and called unchanged with assembly=True. Its raw compiler/kernel argv, exit codes, streams, resource records, source cohort and named standard-axiom checks remain authoritative."},
        {"topic": "Exact theorem contracts", "assessment": "Earlier independent literal review restated all five full types: arbitrary 14-weight D2 donor and original rows1/4 transfer, with original hypotheses only. No seed/symmetry/certificate or new donor premise was introduced."},
        {"topic": "Producer-consumer interfaces", "assessment": "All direct shard-report keys were independently compared to the actual original producer AST. Counts now come from strict_proof_authentication. The same checked object must equal the original embedded bundle authentication."},
        {"topic": "Imported union", "assessment": "24 exact 53-leaf cohorts cover 1272 distinct leaves; identical common entries and exact exports yield the 1286-module imported metadata union, reconciled with the original final import record and runtime identity."},
        {"topic": "Raw inventories", "assessment": "The entire final ZIP, every file length/CRC/hash and exact extracted inventory are checked. Original 48 downloaded receipt/object member metadata inventories are reconstructed, including exact sorted receipt-SHA256SUMS and canonical object manifest JSON."},
        {"topic": "Omitted objects", "assessment": "Original proof SHA256SUMS covers all retained files and only the exact omitted primary/private/server object families. New object bodies, headers and runtime binaries are deliberately not claimed rehashed."},
        {"topic": "Failure and scope", "assessment": "Main starts with rejected/complete=false, only updates to success after authenticate returns fully, preserves real exceptions/check prefixes and exits1 on rejection. Success remains receipt-only D2 plus original rows1/4; no registeredH2, fullE128, stock or upstream claim."},
        {"topic": "Hosted execution dependency", "assessment": "Actual shard report execution, raw subprocess receipts and immutable control checkout must still be bound by the separately reviewed hosted driver and actual terminal artifact. This source-only review is not actual proof acceptance."}
    ]
    report = {
        'schema_version': 1, 'session_id': 'sess-20261214-0607-026b',
        'scope': 'd2_full_receipt_closeout_026b',
        'claim_commit': '2de3d8d7b2eaa1249388c9ccea257d42fa765ad0',
        'created_at_utc': datetime.now(timezone.utc).isoformat(),
        'status': 'SOURCE_ONLY_E128_FINAL_RECEIPT_READER_REVIEW_PASS',
        'reader': bind(reader_path), 'producer': bind(producer_path),
        'reproducer': bind(Path(__file__)), 'freeze': bind(ROOT / 'review/reader-freeze-corrected.json'),
        'foundation_review': bind(foundation_path), 'focused_test_report': bind(tests_path),
        'checks_passed': len(CHECKS), 'checks_failed': 0, 'checks': CHECKS,
        'manual_source_review': reviewed_semantics,
        'resolved_findings': [
            'Pre-import unpinned Python/native/bytecode shadow files now rejected.',
            'Both executable parser trees must reside outside the extracted receipt.',
            'Empty ZIP directories now require zero size and CRC.',
            'Both shard-count accesses now follow the actual original nested report schema.'
        ],
        'expected_counts': freeze['expected_counts'],
        'blocking_findings': [], 'parent_can_freeze_this_exact_reader': True,
        'parent_can_infer_actual_native_acceptance': False,
        'hosted_driver_and_terminal_artifact_review_still_required': True,
        'original_archive_downloaded_by_reviewer': False,
        'reader_imported_or_executed_by_reviewer': False,
        'original_parser_imported_by_reviewer': False,
        'new_native_or_kernel_execution': False,
        'archive_code_executed': False,
        'new_object_body_or_header_validation': False,
        'git_ref_or_repository_mutation': False,
        'preservation_notes': 'Prior frozen sources and genuine offline refusal outputs remain. Intermediate synthetic test summaries with reused fixture filenames are explicitly superseded, not misrepresented as preserved raw outputs.'
    }
    report['reviewer_precondition_failure'] = bind(OUT.with_name('reader-static-review-attempt1.json'))
    OUT.write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'status': report['status'], 'checks_passed': len(CHECKS), 'report': bind(OUT)}, sort_keys=True))


if __name__ == '__main__':
    main()
