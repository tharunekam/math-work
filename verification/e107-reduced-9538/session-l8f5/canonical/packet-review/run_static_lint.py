#!/usr/bin/env python3
"""Run unchanged upstream Python lint on the frozen full E107 candidate packet.

No Lean runtime is invoked. Candidate files are read-only hardlinks into an
isolated root; only this script's temporary copies of five data files are
removed after the run. Raw per-file output and all identities are retained.
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time
import zipfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
WORKSPACE = ROOT.parent
MANIFEST_SHA = "e918804698ee0f23113afeccbf1171647097d1393b00fa038b36c234ba504a17"
UPSTREAM = "294197a77e1bd430e6339830195952a35973009b"
SOURCE_ZIP_SHA = "c92dd68c317f3701012cbbe5b191c969d26b18f8de9a25601247b20f580721ab"
PINS = {
    "tools/lint.py": (36509, "1de1860775096b64aa201a05483e73a5b8309d61", "177a1cef5ed2f5dee19bd66cac0d1c0d11e73b1f4c05aa939248cfd7462f9d0f"),
    "tools/large_proofs.txt": (457, "6b81caa744f8df65222a8262aace22bb90e7dd09", "7a9617c892e3ae0df7920a030c333b7e0b64b939b23035a7c17596a24b482c73"),
    "data/catalog.json": (3585891, "9c9b1d20803851094031450fef9edfa7c1ff393a", "c7302b2a3c6110f884b380a4d9b26743a9e88dd47e6b8e3829fd575f4083e015"),
    "data/extra.json": (444626, "59b2553869490d189666e27e2829ef474745ade8", "e48871bb7f1b00596561f85b02328f17b5991562b57fbbd0fe9cc932d7a56a0a"),
    "data/extra2.json": (12262324, "f1023327246b38c6ee483d1b18d4270071dc0b2d", "3cc27dfb3b289d7e5c9134dc07587d192578e73e7d4818effad85d75d97a1923"),
    "data/extra3.json.gz": (14029524, "7668ef6da2e272c866a4a99fba4a81da7de9c635", "4e11e7ac496237d2d45725701ddd92ea9cf95a5b8938934182d0796018724a84"),
    "data/placeholders.json": (16891, "c7e3a90b0b2fa2534c58799709dbd2416c98ab3a", "98184f51c141da93a807c219b9a73241229e1c4ef1ec610260dbd4278b18be50"),
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def identity(data):
    return {"bytes": len(data), "sha256": digest(data),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def check_id(data, expected):
    actual = identity(data)
    assert all(actual[k] == expected[k] for k in actual), (actual, expected)
    return actual


def pin_row(path):
    size, git_blob, sha = PINS[path]
    return {"bytes": size, "git_blob": git_blob, "sha256": sha}


def hardlink(source, target):
    target.parent.mkdir(parents=True, exist_ok=True)
    assert not target.exists(), target
    os.link(source, target)


def save(name, value):
    (HERE / name).write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def main():
    manifest_path = ROOT / "packet/full-packet-manifest.json"
    manifest_bytes = manifest_path.read_bytes()
    assert digest(manifest_bytes) == MANIFEST_SHA
    manifest = json.loads(manifest_bytes)
    assert manifest["native_lean_checked"] is False and manifest["stock_checked"] is False
    request_bytes = (ROOT / "gate/request.json").read_bytes()
    request = json.loads(request_bytes)
    assert request["upstream"]["commit"] == UPSTREAM
    trusted = {x["path"]: x for x in request["upstream"]["trusted_files"]}
    for path in PINS:
        assert trusted[path]["git_blob"] == PINS[path][1]
        assert trusted[path]["bytes"] == PINS[path][0]
    rows = [{**manifest["root"], "kind": "reduction"}] + manifest["files"]
    assert len(rows) == 52 and len({x["path"] for x in rows}) == 52
    actual_paths = {str(p.relative_to(ROOT / "full-candidate")) for p in (ROOT / "full-candidate").rglob("*.lean")}
    assert actual_paths == {x["path"] for x in rows}
    stage = HERE / "lint-root"
    assert not stage.exists(), "Use a fresh owned lint-root; never overwrite evidence."
    stage.mkdir()
    logs = HERE / "lint-raw"
    logs.mkdir(exist_ok=False)
    inputs = []
    for row in rows:
        path = row["path"]
        source = ROOT / "full-candidate" / path
        actual = check_id(source.read_bytes(), row)
        hardlink(source, stage / path)
        inputs.append({"path": path, "role": "candidate", **actual})
    for row in request["canonical"]:
        path = row["path"]
        source = ROOT / "gate/reference" / path
        actual = check_id(source.read_bytes(), row)
        hardlink(source, stage / path)
        inputs.append({"path": path, "role": "canonical-ancestor", **actual})
    for path in ["tools/lint.py", "tools/large_proofs.txt"]:
        source = ROOT / "gate/local-lint-corrected" / path
        actual = check_id(source.read_bytes(), pin_row(path))
        hardlink(source, stage / path)
        inputs.append({"path": path, "role": "unchanged-upstream-tool", **actual})
    archive = WORKSPACE / "a325-pr227235-stock-result/a325480-pr227235-stock-48909269434-attempt1.zip"
    with archive.open("rb") as handle:
        h = hashlib.sha256()
        for block in iter(lambda: handle.read(1024 * 1024), b""):
            h.update(block)
    assert h.hexdigest() == SOURCE_ZIP_SHA
    data_paths = []
    records = []
    receipt = {"schema": "e107-full-packet-unchanged-local-lint-l8f5-v1",
               "session": "sess-20261211-2248-l8f5", "upstream_commit": UPSTREAM,
               "manifest": identity(manifest_bytes), "gate_request": identity(request_bytes),
               "runner": identity(Path(__file__).read_bytes()),
               "python_executable": sys.executable, "python_version": sys.version,
               "source_archive": {"path": str(archive), "sha256": SOURCE_ZIP_SHA},
               "inputs": inputs, "commands": records,
               "native_lean_checked": False, "stock_checked": False,
               "registered_H2_proved": False, "root_problem_proved": False,
               "all_lint_passed": False, "status": "INCOMPLETE"}
    try:
        with zipfile.ZipFile(archive) as z:
            for path in PINS:
                if not path.startswith("data/"):
                    continue
                suffix = "/inputs/upstream/" + path
                members = [x for x in z.namelist() if x.endswith(suffix)]
                assert len(members) == 1, (path, members)
                data = z.read(members[0])
                actual = check_id(data, pin_row(path))
                target = stage / path
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(data)
                data_paths.append(target)
                inputs.append({"path": path, "role": "unchanged-upstream-registry",
                               "original_artifact_member": members[0], **actual})
        save("lint-inputs.json", inputs)
        for n, row in enumerate(rows):
            path = row["path"]
            command = ["python3", "-I", "tools/lint.py", path, "data/catalog.json"]
            started = time.monotonic()
            result = subprocess.run(command, cwd=stage, capture_output=True, timeout=120)
            seconds = time.monotonic() - started
            stem = f"{n:02d}"
            (logs / f"{stem}.stdout").write_bytes(result.stdout)
            (logs / f"{stem}.stderr").write_bytes(result.stderr)
            try:
                verdict = json.loads(result.stdout)
            except (UnicodeDecodeError, json.JSONDecodeError):
                verdict = None
            stem_name = Path(path).stem
            is_reduction = row["kind"] == "reduction"
            namespace = "OMA.R_" + stem_name.replace(".", "_")
            expected = {"file": path, "problem": stem_name,
                        "type": "reduction" if is_reduction else "step",
                        "theorem": namespace + ".main" if is_reduction else "OMA.solution"}
            if is_reduction:
                expected["module"] = "OMAReductions.R_" + stem_name.replace(".", "_")
            if "target" in row:
                expected["target"] = row["target"]
                expected["imports"] = row["parent_module"]
            else:
                parent = request["canonical"][-1]
                expected["imports"] = parent["module"]
                expected["target"] = parent["module"].replace("OMAReductions.", "OMA.") + ".H2"
            fields = {key: isinstance(verdict, dict) and verdict.get(key) == value
                      for key, value in expected.items()}
            source_unchanged = identity((stage / path).read_bytes()) == identity((ROOT / "full-candidate" / path).read_bytes()) == {k: row[k] for k in ("bytes", "sha256", "git_blob")}
            passed = result.returncode == 0 and isinstance(verdict, dict) and verdict.get("ok") is True and not verdict.get("errors") and all(fields.values()) and source_unchanged
            records.append({"ordinal": n, "source": {"path": path, **{k: row[k] for k in ("bytes", "sha256", "git_blob")}},
                            "argv": command, "cwd": str(stage), "exit_code": result.returncode,
                            "seconds": round(seconds, 6), "stdout_path": f"lint-raw/{stem}.stdout",
                            "stderr_path": f"lint-raw/{stem}.stderr", "stdout": identity(result.stdout),
                            "stderr": identity(result.stderr), "verdict": verdict,
                            "expected": expected, "field_matches": fields,
                            "source_unchanged": source_unchanged, "passed": passed})
            print(f"{n+1}/52 {'PASS' if passed else 'FAIL'} {path}", flush=True)
            save("lint-receipt.json", receipt)
        assert (ROOT / "packet/full-packet-manifest.json").read_bytes() == manifest_bytes
        assert (ROOT / "gate/request.json").read_bytes() == request_bytes
        for entry in inputs:
            check_id((stage / entry["path"]).read_bytes(), entry)
        receipt["all_lint_passed"] = len(records) == 52 and all(x["passed"] for x in records)
        receipt["status"] = "STATIC_LINT_PASS" if receipt["all_lint_passed"] else "STATIC_LINT_FAILED"
        return 0 if receipt["all_lint_passed"] else 2
    except Exception as exc:
        receipt["status"] = "LINT_RUN_INCOMPLETE"
        receipt["failure"] = {"type": type(exc).__name__, "message": str(exc)}
        raise
    finally:
        removed = []
        for path in data_paths:
            if path.exists():
                check_id(path.read_bytes(), pin_row(str(path.relative_to(stage))))
                removed.append(str(path.relative_to(stage)))
                path.unlink()
        receipt["temporary_registry_copies_removed"] = removed
        save("lint-receipt.json", receipt)


if __name__ == "__main__":
    sys.exit(main())
