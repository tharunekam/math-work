#!/usr/bin/env python3
"""Independent producer-schema review and refusal tests, without proof artifacts."""
import argparse
import ast
import hashlib
import io
import json
from pathlib import Path
import stat
import struct
import subprocess
import types
import zipfile


def binding(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def dictionary_keys(tree, name, function=None):
    region = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == function) if function else tree
    result = set()
    for node in ast.walk(region):
        if isinstance(node, ast.Assign) and isinstance(node.value, ast.Dict) and any(isinstance(t, ast.Name) and t.id == name for t in node.targets):
            result.update(k.value for k in node.value.keys if isinstance(k, ast.Constant) and isinstance(k.value, str))
        if isinstance(node, ast.Assign):
            for target in node.targets:
                if isinstance(target, ast.Subscript) and isinstance(target.value, ast.Name) and target.value.id == name and isinstance(target.slice, ast.Constant):
                    result.add(target.slice.value)
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute) and isinstance(node.func.value, ast.Name) and node.func.value.id == name and node.func.attr == "update":
            result.update(k.arg for k in node.keywords if k.arg is not None)
    return result


def direct_reads(tree, function, name):
    region = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == function)
    return {n.slice.value for n in ast.walk(region) if isinstance(n, ast.Subscript) and isinstance(n.ctx, ast.Load)
            and isinstance(n.value, ast.Name) and n.value.id == name and isinstance(n.slice, ast.Constant)}


def literals(tree):
    out = {}
    for node in tree.body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            try:
                out[node.targets[0].id] = ast.literal_eval(node.value)
            except (ValueError, TypeError):
                pass
    return out


def load(path):
    raw = path.read_bytes()
    module = types.ModuleType("reviewed_outer_no_main")
    module.__file__ = str(path)
    exec(compile(raw, str(path), "exec"), module.__dict__)
    return module, raw


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--reader", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if args.output.exists():
        raise FileExistsError("Refusing review overwrite")
    base = Path(__file__).resolve().parents[1]
    root = args.output.parent
    fixtures = root / (args.output.stem + "-fixtures")
    fixtures.mkdir(exist_ok=False)
    outer, raw = load(args.reader)
    source_paths = {"outer": args.reader, "driver": base / "controls/run_receipt_audit.py",
                    "inner": base / "controls/authenticate_final_receipt.py",
                    "shard": base / "eligibility/receipt-only-authenticator.py",
                    "workflow": base / "controls/prepared-workflow.yml"}
    sources = {k: p.read_bytes() for k, p in source_paths.items()}
    trees = {k: ast.parse(v) for k, v in sources.items() if k != "workflow"}
    pins = {k: binding(v) for k, v in sources.items()}
    cases = []
    def check(label, condition):
        cases.append({"check": label, "passed": bool(condition)})
    def refuses(label, callback):
        error = None
        try:
            callback()
        except Exception as exc:
            error = {"type": type(exc).__name__, "message": str(exc)}
        cases.append({"check": label, "passed": error is not None, "error": error})
    check("frozen final outer exact source", pins["outer"]["sha256"] == "8c5904c831f1ea0a5540a6bbf59047e130cc8cf557d63849c4c2c46e630b4fe9")
    check("reviewed producer exact source", pins["driver"]["sha256"] == "3328ac215f97037089958de52c0eb778bdbf78fcd430430b6f1d7d86db8d3a1c")
    check("reviewed final inner reader hard pin", outer.FINAL_READER == pins["inner"])
    check("unchanged original shard reader hard pin", outer.SHARD_READER == pins["shard"])
    check("all four Python sources parse without execution of producer or original parsers", len(trees) == 4)
    o, h = literals(trees["outer"]), literals(trees["driver"])
    for ours, theirs in [("SESSION", "SESSION"), ("SCOPE", "SCOPE"), ("REPOSITORY", "REPOSITORY"), ("BRANCH", "BRANCH"),
                         ("CLAIM", "CLAIM"), ("ORIGINAL_ACTIVATION", "ACTIVATION"), ("ORIGINAL_ARCHIVES", "ARCHIVE_COMMIT"),
                         ("ORIGINAL_SOURCE", "SOURCE"), ("ORIGINAL_TREE", "SOURCE_TREE"), ("PLAN", "PLAN_PIN"),
                         ("INDEX", "INDEX_PIN"), ("COUNTS", "COUNTS"), ("SUMMARY_STATUS", "COMPLETE_STATUS"), ("FINAL_STATUS", "FINAL_STATUS")]:
        check("producer/outer constant agreement " + ours, o[ours] == h[theirs])
    invocation_keys = dictionary_keys(trees["driver"], "record", "invoke_reader")
    check("all outer invocation fields are produced", direct_reads(trees["outer"], "invocation", "inv") <= invocation_keys)
    ownership_keys = dictionary_keys(trees["driver"], "record", "active_ownership")
    check("all outer ownership fields are produced", direct_reads(trees["outer"], "ownership", "record") <= ownership_keys)
    summary_keys = dictionary_keys(trees["driver"], "state")
    check("all outer summary fields are produced", direct_reads(trees["outer"], "authenticate", "summary") <= summary_keys)
    command_keys = dictionary_keys(trees["driver"], "record")
    check("all outer transport command fields are produced", direct_reads(trees["outer"], "operations", "row") <= command_keys)
    shard_keys = dictionary_keys(trees["shard"], "report")
    read_keys = direct_reads(trees["outer"], "authenticate", "report")
    check("all directly consumed original shard report fields are original producer fields", read_keys <= shard_keys)
    inner_keys = dictionary_keys(trees["inner"], "report")
    for node in ast.walk(trees["inner"]):
        if isinstance(node, ast.Return) and isinstance(node.value, ast.Dict):
            inner_keys.update(k.value for k in node.value.keys if isinstance(k, ast.Constant) and isinstance(k.value, str))
    check("all directly consumed final report fields are inner producer fields", direct_reads(trees["outer"], "authenticate", "final") <= inner_keys)
    check("inner report sys.argv is compared with actual isolated invocation", 'report["argv"] == argv[2:]' in raw.decode())
    check("ZIP inventory uses exact byte string authenticated by outer digest", "zipfile.ZipFile(io.BytesIO(raw_archive))" in raw.decode())
    forbidden = {"exec", "eval", "compile", "__import__"}
    check("outer never dynamically executes archive/source code", not any(isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in forbidden for n in ast.walk(trees["outer"])))
    check("outer has no process/network client import", not any(isinstance(n, (ast.Import, ast.ImportFrom)) and any(a.name.split('.')[0] in {"subprocess", "requests", "urllib", "importlib"} for a in n.names) for n in ast.walk(trees["outer"])))

    def create_zip(name, entries, patch=None):
        buffer = io.BytesIO()
        with zipfile.ZipFile(buffer, "w", compression=zipfile.ZIP_STORED) as archive:
            for path, body, mode in entries:
                info = zipfile.ZipInfo(path)
                info.external_attr = mode << 16
                archive.writestr(info, body)
        data = bytearray(buffer.getvalue())
        if patch:
            patch(data)
        path = fixtures / name
        with path.open("xb") as f:
            f.write(data)
        return path
    safe = [("AUDIT_OUTPUT_MANIFEST.json", b"{}", stat.S_IFREG), ("audit-summary.json", b"{}", stat.S_IFREG)]
    path = create_zip("safe-transport-only.zip", safe)
    filemap, archive_binding, zip_report = outer.zip_data(path, outer.Audit())
    check("transport-only ZIP reads exact two data files and CRCs without proof acceptance", set(filemap) == {x[0] for x in safe} and archive_binding == binding(path.read_bytes()) and zip_report["all_member_crc_checked"] is True)
    for label, extra in [
        ("path traversal", [("../bad", b"x", stat.S_IFREG)]),
        ("absolute path", [("/bad", b"x", stat.S_IFREG)]),
        ("symlink", [("linked", b"target", stat.S_IFLNK)]),
        ("file-directory prefix collision", [("a", b"file", stat.S_IFREG), ("a/b", b"body", stat.S_IFREG)]),
        ("nonempty directory", [("a/", b"unexpected", stat.S_IFDIR)]),
    ]:
        z = create_zip(label.replace(" ", "-") + ".zip", safe + extra)
        refuses("ZIP rejects " + label, lambda z=z: outer.zip_data(z, outer.Audit()))
    def bad_crc(data):
        local = data.index(b"PK\x03\x04")
        central = data.index(b"PK\x01\x02")
        data[local + 14:local + 18] = struct.pack("<I", 1)
        data[central + 16:central + 20] = struct.pack("<I", 1)
    empty_bad = create_zip("bad-empty-directory-crc.zip", [("empty/", b"", stat.S_IFDIR)] + safe, bad_crc)
    refuses("ZIP rejects malformed empty directory CRC", lambda: outer.zip_data(empty_bad, outer.Audit()))
    no_manifest = create_zip("missing-manifest.zip", [("audit-summary.json", b"{}", stat.S_IFREG)])
    refuses("ZIP rejects missing complete inventory", lambda: outer.zip_data(no_manifest, outer.Audit()))
    refuses("duplicate JSON keys refused", lambda: outer.decode('{"same": 1, "same": 2}'))

    # This is an actual missing-input invocation, not a reconstructed proof run.
    report = fixtures / "actual-missing-input-refusal.json"
    argv = ["python3", "-I", str(args.reader), "--archive", str(fixtures / "absent.zip"),
            "--metadata", str(fixtures / "absent-metadata.json"), "--source-manifest", str(fixtures / "absent-manifest.json"),
            "--output", str(report), "--manifest-sha256", pins["outer"]["sha256"], "--source-commit", outer.CLAIM,
            "--activation-commit", outer.CLAIM, "--workflow-sha256", pins["workflow"]["sha256"], "--require-pass"]
    process = subprocess.run(argv, capture_output=True, timeout=30)
    for suffix, stream in [("stdout", process.stdout), ("stderr", process.stderr)]:
        with (fixtures / ("actual-missing-input-refusal." + suffix)).open("xb") as f:
            f.write(stream)
    data = json.loads(report.read_bytes())
    check("actual missing input exits nonzero and preserves explicit failure", process.returncode == 1 and data["complete"] is False and data["status"] == "REJECTED_HOSTED_ORIGINAL_D2_RECEIPT_AUDIT" and data["error"]["type"] == "FileNotFoundError")
    check("actual refusal retains no proof/body/claim acceptance", all(data[k] is False for k in ["new_lean_or_kernel_execution", "archive_code_executed", "new_object_body_reauthentication", "full_Erdos128_proved", "registered_H2_proved"]) and data["stock_verdict"] is None)
    before = report.read_bytes()
    retry = subprocess.run(argv, capture_output=True, timeout=30)
    for suffix, stream in [("stdout", retry.stdout), ("stderr", retry.stderr)]:
        with (fixtures / ("refusal-overwrite-retry." + suffix)).open("xb") as f:
            f.write(stream)
    check("existing refusal is immutable and overwrite retry fails", retry.returncode != 0 and report.read_bytes() == before and b"Refusing to overwrite" in retry.stderr)
    check("all reviewed source bytes unchanged after tests", all(p.read_bytes() == sources[k] for k, p in source_paths.items()))
    result = {"schema_version": 1, "scope": "Independent source/producer-schema and transport/refusal review only",
              "sources": {k: {"path": str(source_paths[k]), **pins[k]} for k in source_paths}, "checks": cases,
              "checked_count": len(cases), "failed_checks": [c for c in cases if not c["passed"]],
              "complete": all(c["passed"] for c in cases),
              "actual_refusal": {"argv": argv, "exit_code": process.returncode, "stdout": binding(process.stdout), "stderr": binding(process.stderr), "report": binding(before)},
              "overwrite_refusal": {"argv": argv, "exit_code": retry.returncode, "stdout": binding(retry.stdout), "stderr": binding(retry.stderr)},
              "fixtures": [{"path": str(p.relative_to(root)), **binding(p.read_bytes())} for p in sorted(fixtures.iterdir())],
              "new_lean_or_kernel_execution": False, "real_artifact_authentication": False, "synthetic_proof_acceptance": False,
              "remote_mutation": False, "producer_or_original_parser_execution": False}
    with args.output.open("x") as stream:
        json.dump(result, stream, indent=2, sort_keys=True)
        stream.write("\n")
    print(json.dumps({"checked_count": len(cases), "failed_count": len(result["failed_checks"]), "complete": result["complete"],
                      "report": binding(args.output.read_bytes())}, sort_keys=True))
    return 0 if result["complete"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
