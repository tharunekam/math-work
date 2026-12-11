#!/usr/bin/env python3
"""Run one current stock gate on an exact clean child of canonical main.

Adapted from the accepted cca8 harness; the stock checker and logging wrapper are unchanged.
"""
import argparse
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
import time


def now():
    return dt.datetime.now(dt.timezone.utc).isoformat()


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def hashes(data):
    return {
        "bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
        "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
    }


def bound_bytes(root, path, expected):
    data = (root / path).read_bytes()
    actual = hashes(data)
    for key in ("sha256", "git_blob", "bytes"):
        require(actual[key] == expected[key], f"{path}: {key} differs")
    return data, actual


def preflight(candidate, cfg):
    require(cfg.get("session") == "sess-20261211-2010-3823", "unexpected session")
    for key in ("candidate_commit", "upstream_base"):
        require(re.fullmatch(r"[0-9a-f]{40}", str(cfg.get(key, ""))) is not None,
                f"{key} is unresolved or malformed; this draft must not run")
    require(len(cfg["sources"]) == len(cfg["checks"]) == 1,
            "this harness permits exactly one candidate and one stock gate")
    require(cfg["sources"][0]["path"] == cfg["checks"][0]["path"] ==
            "reductions/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R2.lean",
            "only the declared semantic R2 may be checked")
    require(candidate.is_dir(), "candidate checkout missing")
    head = git(candidate, "rev-parse", "HEAD").decode().strip()
    require(head == cfg["candidate_commit"], f"candidate HEAD is {head}")
    tree = git(candidate, "rev-parse", "HEAD^{tree}").decode().strip()
    require(tree == cfg["candidate_tree"], f"candidate tree is {tree}")
    parent = git(candidate, "show", "-s", "--format=%P", head).decode().strip()
    require(parent == cfg["upstream_base"], f"unexpected candidate parent: {parent}")
    sparse = subprocess.run(
        ["git", "-C", str(candidate), "config", "--bool", "core.sparseCheckout"],
        capture_output=True, text=True,
    ).stdout.strip()
    require(sparse != "true" or cfg.get("checkout_policy") == "exact_sparse_registered_ancestry",
            "sparse checkout requires the pinned exact-ancestry policy")
    dirty = git(candidate, "status", "--porcelain=v1", "--untracked-files=all").decode()
    require(not dirty, f"candidate worktree is not clean: {dirty[:1500]}")
    diff = git(candidate, "diff", "--name-status", cfg["upstream_base"], head).decode().splitlines()
    expected = sorted("A\t" + entry["path"] for entry in cfg["sources"])
    require(sorted(diff) == expected, "candidate must contain exactly the declared single addition")
    bindings = {}
    for entry in cfg["sources"]:
        _, bindings[entry["path"]] = bound_bytes(candidate, entry["path"], entry)
    for path, entry in cfg["trusted_inputs"].items():
        data, bindings[path] = bound_bytes(candidate, path, entry)
        require(data == git(candidate, "show", cfg["upstream_base"] + ":" + path),
                f"trusted input differs from actual upstream base: {path}")
    catalog = json.loads((candidate / "data/catalog.json").read_bytes())
    require(catalog["meta"]["upstreamCommit"] == cfg["formal_commit"], "catalog FC pin differs")
    return {"time": now(), "candidate": head, "tree": tree, "upstream_base": parent, "clean": True, "sparse_checkout": sparse == "true",
            "added_files": diff, "bindings": bindings}


def dependency_audit(formal, cfg, compiler_receipt):
    require(git(formal, "rev-parse", "HEAD").decode().strip() == cfg["formal_commit"],
            "Formal Conjectures commit differs")
    for path in ("lean-toolchain", "lake-manifest.json", "lakefile.toml"):
        require((formal / path).read_bytes() == git(formal, "show", "HEAD:" + path),
                f"original Formal Conjectures file differs before stock: {path}")
    require((formal / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1",
            "unexpected Lean toolchain")
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    require("4.33.1" in version and cfg["lean_commit"] in version, "unexpected native Lean")
    receipt = json.loads(compiler_receipt.read_bytes())
    require(receipt["archive_sha256"] == cfg["lean_archive_sha256"], "archive digest receipt differs")
    require(receipt["archive_url"] == cfg["lean_archive_url"], "archive URL differs")
    lean = Path(shutil.which("lean") or "")
    lake = Path(shutil.which("lake") or "")
    require(lean.is_file() and lake.is_file(), "native lean/lake executable absent")
    require(hashlib.sha256(lean.read_bytes()).hexdigest() == receipt["lean_exe_sha256"],
            "Lean executable does not match verified archive installation")
    require(hashlib.sha256(lake.read_bytes()).hexdigest() == receipt["lake_exe_sha256"],
            "Lake executable does not match verified archive installation")
    manifest = json.loads((formal / "lake-manifest.json").read_bytes())
    packages = {}
    for entry in manifest["packages"]:
        directory = formal / ".lake/packages" / entry["name"]
        actual = git(directory, "rev-parse", "HEAD").decode().strip()
        require(actual == entry["rev"], f"dependency pin differs: {entry['name']}")
        require(not git(directory, "status", "--porcelain=v1", "--untracked-files=no").strip(),
                f"dependency tracked source changed: {entry['name']}")
        packages[entry["name"]] = actual
    require(packages["mathlib"] == cfg["mathlib_commit"], "Mathlib pin differs")
    return {"time": now(), "formal_commit": cfg["formal_commit"], "lean_version": version,
            "compiler_receipt": receipt, "package_commits": packages}


def extract_messages(trace, destination):
    """Read xtrace's quoted MSGS assignment without evaluating any shell code."""
    lines = trace.read_text(encoding="utf-8", errors="replace").splitlines(keepends=True)
    records = []
    for i, line in enumerate(lines):
        if not line.startswith("+ MSGS="):
            continue
        text = line[2:]
        for next_line in lines[i + 1:] + [""]:
            try:
                words = shlex.split(text, posix=True)
            except ValueError:
                text += next_line
                continue
            if len(words) == 1 and words[0].startswith("MSGS="):
                value = words[0][5:]
                parsed = []
                try:
                    for part in value.splitlines():
                        if part.strip():
                            parsed.append(json.loads(part))
                except json.JSONDecodeError:
                    break
                destination.write_text(value + ("\n" if value else ""), encoding="utf-8")
                records = parsed
            break
    return records


def audit_messages(messages, expected_theorem):
    markers = [m for m in messages if isinstance(m, dict)
               and re.fullmatch(r"OMA_AUDIT_[0-9a-f]{32}", str(m.get("data", "")))
               and m.get("severity") == "information"]
    require(len(markers) == 1, "raw output lacks a unique stock nonce")
    marker = markers[0]
    filename = marker["fileName"]
    marker_line = marker["pos"]["line"]
    def at(m, line):
        return (isinstance(m, dict) and m.get("severity") == "information"
                and m.get("fileName") == filename and not m.get("caption")
                and isinstance(m.get("pos"), dict)
                and m["pos"].get("line") == line and m["pos"].get("column") == 0)
    guards = [m for m in messages if at(m, marker_line - 1) and m.get("data") == "OMA guard: ok"]
    require(len(guards) == 1, "trusted statement guard absent at the stock guard line")
    reports = [m for m in messages if at(m, marker_line + 1)
               and str(m.get("data", "")).startswith("'" + expected_theorem + "'")]
    require(len(reports) == 1, "named axiom report absent at stock audit line")
    report = reports[0]["data"].rstrip()
    none = "'" + expected_theorem + "' does not depend on any axioms"
    if report == none:
        axioms = []
    else:
        match = re.fullmatch(re.escape("'" + expected_theorem + "'") +
                             r" depends on axioms: \[([^\]]*)\]", report)
        require(match is not None, "unrecognized named axiom report")
        axioms = [x.strip() for x in match.group(1).replace("\n", " ").split(",") if x.strip()]
    require(set(axioms) <= {"propext", "Classical.choice", "Quot.sound"}, "unexpected axioms")
    return {"guard": guards[0], "nonce": marker["data"], "axioms": axioms,
            "named_axiom_message": reports[0],
            "warnings": sum(isinstance(m, dict) and m.get("severity") == "warning" for m in messages),
            "warning_policy": "Unmodified stock policy; warnings are preserved and not suppressed."}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--config", type=Path, required=True)
    parser.add_argument("--candidate", type=Path, required=True)
    parser.add_argument("--formal", type=Path)
    parser.add_argument("--compiler-receipt", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--preflight-only", action="store_true")
    args = parser.parse_args()
    cfg = json.loads(args.config.read_bytes())
    candidate, out = args.candidate.resolve(), args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    summary = {"session": cfg["session"], "started": now(), "checks": [],
               "status": "running", "publication": "VERIFICATION_ONLY_NO_SUBMISSION_ACTION"}
    write_json(out / "summary.json", summary)
    try:
        initial = preflight(candidate, cfg)
        write_json(out / "preflight.json", initial)
        if args.preflight_only:
            summary["status"] = "preflight_passed"
            return 0
        require(args.formal and args.compiler_receipt, "--formal and --compiler-receipt are required")
        require(os.environ.get("OMA_NO_LOCAL_CHECKS", "0") == "0",
                "OMA_NO_LOCAL_CHECKS prohibits this runner")
        for key in ("OMA_FC_TEMPLATE", "OMA_FC_SHARED_SOURCES", "OMA_CHECK_GIT_SOURCE",
                    "LEAN_PATH", "LEAN_SYSROOT", "LEAN_SRC_PATH", "LAKE_HOME",
                    "MATHLIB_CACHE_GET_URL", "MATHLIB_CACHE_FROM", "MATHLIB_CACHE_REPO_SCOPE"):
            require(not os.environ.get(key), f"unsupported inherited {key}")
        formal = args.formal.resolve()
        dependencies = dependency_audit(formal, cfg, args.compiler_receipt.resolve())
        write_json(out / "dependencies.json", dependencies)
        shutil.copyfile(args.config, out / "config.json")
        for entry in cfg["sources"]:
            dst = out / "inputs" / entry["path"]
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(candidate / entry["path"], dst)
        for path in cfg["trusted_inputs"]:
            dst = out / "inputs" / path
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(candidate / path, dst)
        wrapper = Path(__file__).with_name("stock-check.sh").resolve()
        bound_bytes(wrapper.parent, wrapper.name, cfg["stock_wrapper"])
        shutil.copyfile(wrapper, out / "stock-check.sh")
        shutil.copyfile(Path(__file__), out / "driver.py")
        for number, entry in enumerate(cfg["checks"], 1):
            preflight(candidate, cfg)
            directory = out / f"{number:02d}-{entry['label']}"
            directory.mkdir()
            command = ["bash", str(wrapper), str(candidate), str(formal), entry["path"], str(directory)]
            record = {"session": cfg["session"], "number": number, "file": entry["path"], "source": cfg["sources"][0], "command": command, "started": now()}
            write_json(directory / "command.json", record)
            print("Checking " + entry["path"], flush=True)
            start = time.monotonic()
            completed = subprocess.run(command)
            record.update(exit_code=completed.returncode, elapsed_seconds=time.monotonic() - start,
                          finished=now())
            messages = extract_messages(directory / "stock.xtrace.log", directory / "lean-messages.jsonl")
            verdict_path = directory / "verdict.json"
            verdict = json.loads(verdict_path.read_bytes()) if verdict_path.exists() else None
            record["verdict"] = verdict
            record["captured_lean_messages"] = len(messages)
            record["raw_artifacts"] = {name: hashes((directory / name).read_bytes())
                for name in ("stock.stdout.log", "stock.stderr.log", "stock.xtrace.log", "check.exit",
                             "verdict.json", "lean-messages.jsonl") if (directory / name).exists()}
            summary["checks"].append(record)
            write_json(directory / "result.json", record)
            write_json(out / "summary.json", summary)
            require(completed.returncode == 0, f"stock check failed: {entry['path']}")
            require(isinstance(verdict, dict) and verdict.get("verdict") == "accepted"
                    and verdict.get("ok") is True and verdict.get("errors") == []
                    and verdict.get("file") == entry["path"] and verdict.get("target") == entry["target"]
                    and verdict.get("theorem") == entry["theorem"]
                    and verdict.get("type") == entry["type"]
                    and verdict.get("imports") == entry["imports"]
                    and len(verdict.get("hypotheses") or []) == entry["hypotheses_count"]
                    and hashlib.sha256(json.dumps(verdict.get("hypotheses"), ensure_ascii=False,
                                                  separators=(",", ":")).encode()).hexdigest()
                        == entry["hypotheses_sha256"]
                    and verdict.get("reason") ==
                        "kernel accepted; axioms within propext, Classical.choice, Quot.sound",
                    f"unexpected stock verdict: {entry['path']}")
            record["diagnostic_audit"] = audit_messages(messages, entry["theorem"])
            write_json(directory / "result.json", record)
            write_json(out / "summary.json", summary)
        final = preflight(candidate, cfg)
        write_json(out / "final-source-integrity.json", final)
        summary["status"] = "one_stock_acceptance"
        return 0
    except Exception as exc:
        summary["status"] = "failed"
        summary["error"] = repr(exc)
        print(str(exc), file=sys.stderr, flush=True)
        return 1
    finally:
        summary["finished"] = now()
        write_json(out / "summary.json", summary)


if __name__ == "__main__":
    raise SystemExit(main())
