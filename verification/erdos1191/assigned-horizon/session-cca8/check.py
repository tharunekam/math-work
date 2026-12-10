#!/usr/bin/env python3
"""Compile the exact finite research helper with the original native Lean core."""
import argparse
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

SESSION = "sess-20261210-0036-cca8"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ARCHIVE_SHA256 = "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
SOURCES = [
    ("lemmas/EndpointGapInvolution3727.lean", "cf537c7e3fbb31cda12da4b3aa2acfbdeccd1041",
     "0f48e553e4c1a00df87992baa2d13d3cf232cd2769f83ab2105f0e2429e87c7c"),
    ("lemmas/AssignedHorizonWeightCCA8.lean", "b3326590bf223b5cb70e10ef3ab497549c163ffb",
     "53c965047bc0aeca3e697f211688a61399de8daa44a32bf780bc603c6a74d09e"),
]
DECLARATIONS = ["AssignedHorizonWeightCCA8.assigned_horizon_weight",
                "AssignedHorizonWeightCCA8.consistent_gap_weight"]


def now():
    return dt.datetime.now(dt.timezone.utc).isoformat()


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")


def run(lean, args, work, out, label, env):
    command = [str(lean), "--json", "-DwarningAsError=true", *args]
    record = {"command": command, "cwd": str(work), "started": now()}
    save(out / (label + ".command.json"), record)
    try:
        result = subprocess.run(command, cwd=work, env=env, capture_output=True, timeout=900)
        stdout, stderr, code = result.stdout, result.stderr, result.returncode
        record["exit_code"] = code
    except subprocess.TimeoutExpired as exc:
        stdout, stderr, code = exc.stdout or b"", exc.stderr or b"", None
        record["timeout_seconds"] = 900
    (out / (label + ".stdout.jsonl")).write_bytes(stdout)
    (out / (label + ".stderr.log")).write_bytes(stderr)
    record["finished"] = now()
    save(out / (label + ".result.json"), record)
    require(code == 0, f"{label}: actual compiler did not exit zero ({record})")
    require(not stderr.strip(), f"{label}: unexpected compiler stderr")
    messages = [json.loads(line) for line in stdout.decode("utf-8").splitlines() if line.strip()]
    require(all(m.get("severity") == "information" for m in messages),
            f"{label}: unexpected diagnostic severity")
    return messages


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    repo, lean, out = args.repo.resolve(), args.lean.resolve(), args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    summary = {"session": SESSION, "started": now(), "status": "running",
               "scope": "Finite research helper only; registered H2 remains open.",
               "registered_submission": False, "sources": []}
    try:
        head = subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip()
        require(head == os.environ["GITHUB_SHA"], "source checkout is not the workflow commit")
        summary["source_commit"] = head
        version = subprocess.check_output([str(lean), "--version"], text=True).strip()
        require("4.33.1" in version and LEAN_COMMIT in version, "wrong native compiler")
        summary["compiler"] = {"version": version, "path": str(lean),
                               "exe_sha256": hashlib.sha256(lean.read_bytes()).hexdigest(),
                               "verified_archive_sha256": ARCHIVE_SHA256,
                               "mathlib": "not imported; exact compiler core and one existing helper only"}
        work = out / "compile"
        objects = work / "objects"
        objects.mkdir(parents=True)
        for path, expected_blob, expected_sha in SOURCES:
            data = (repo / path).read_bytes()
            blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
            sha = hashlib.sha256(data).hexdigest()
            require((blob, sha) == (expected_blob, expected_sha), f"source binding differs: {path}")
            tracked = subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD:" + path], text=True).strip()
            require(blob == tracked, f"checkout differs from committed blob: {path}")
            require(not re.search(rb"\b(?:sorry|admit|axiom|native_decide)\b", data),
                    f"unexpected admitted declaration or native decision in source: {path}")
            dst = work / Path(path).name
            dst.write_bytes(data)
            summary["sources"].append({"path": path, "bytes": len(data), "git_blob": blob, "sha256": sha})
        env = os.environ.copy()
        env.pop("LEAN_SYSROOT", None)
        env["LEAN_PATH"] = str(objects)
        summary["LEAN_PATH"] = str(objects)
        save(out / "source-bindings.json", summary)
        for path, _, _ in SOURCES:
            module = Path(path).stem
            print("Compiling " + module, flush=True)
            run(lean, ["-o", str(objects / (module + ".olean")), module + ".lean"],
                work, out, module, env)
        audit = "import AssignedHorizonWeightCCA8\n\n/-! Exact named theorem axiom audit. -/\n\n"
        audit += "".join("#print axioms " + name + "\n" for name in DECLARATIONS)
        (work / "Audit.lean").write_text(audit, encoding="utf-8")
        messages = run(lean, ["Audit.lean"], work, out, "axioms", env)
        require(len(messages) == len(DECLARATIONS), "unexpected number of native audit messages")
        reports = {}
        for number, (name, message) in enumerate(zip(DECLARATIONS, messages), 5):
            require(message.get("pos", {}).get("line") == number
                    and message.get("pos", {}).get("column") == 0, "audit position differs")
            require(Path(message.get("fileName", "")).name == "Audit.lean"
                    and not message.get("caption"), "audit source differs")
            data = message["data"].rstrip()
            pattern = re.escape("'" + name + "'") + r" (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
            match = re.fullmatch(pattern, data)
            require(match is not None, f"wrong named axiom report: {name}")
            axioms = [a.strip() for a in (match.group(1) or "").split(",") if a.strip()]
            require(set(axioms) <= {"propext", "Classical.choice", "Quot.sound"},
                    f"unapproved axiom dependency: {name}")
            reports[name] = {"axioms": axioms, "raw_message": message}
        summary["named_axiom_reports"] = reports
        summary["status"] = "compiled_and_axiom_audited"
        return 0
    except Exception as exc:
        summary["status"] = "failed"
        summary["error"] = repr(exc)
        print(str(exc), file=sys.stderr, flush=True)
        return 1
    finally:
        summary["finished"] = now()
        save(out / "receipt.json", summary)
        shutil.copyfile(Path(__file__), out / "check.py")


if __name__ == "__main__":
    raise SystemExit(main())
