#!/usr/bin/env python3
"""Bounded, independent Lean replays of a commit-pinned pure H3 cell packet.

This checks finite cell theorems only. It never reports a stock OMA verdict.
"""
import argparse
import datetime as dt
import hashlib
import json
import math
import os
from pathlib import Path, PurePosixPath
import re
import resource
import shutil
import signal
import subprocess
import sys
import tarfile
import time

SESSION = "sess-20261211-2240-ced9"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
LEAN_ARCHIVE_SHA256 = "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
BASE_SOURCE_SHA256 = "a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c"
MEMORY_MIB = 3500
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")
MODULE = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*")


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(path):
    with Path(path).open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def save(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".tmp")
    temporary.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    os.replace(temporary, path)


def utc():
    return dt.datetime.now(dt.timezone.utc).isoformat()


def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args], text=True).strip()


def safe_path(value):
    p = PurePosixPath(value)
    require(value and not p.is_absolute() and all(x not in ("", ".", "..") for x in p.parts),
            "unsafe relative path: " + value)
    require(re.fullmatch(r"[A-Za-z0-9_./-]+", value), "unsupported path characters")
    return p


def request(path):
    r = json.loads(Path(path).read_text())
    require(r["schema_version"] == 1 and r["session_id"] == SESSION, "request identity")
    require(r["mode"] in ("pilot", "full"), "mode must be pilot or full")
    require(1 <= r["shards"] <= 24 and 1 <= r["rows_per_block"] <= 10, "batch bounds")
    require(r["rows_per_block"] == 10, "workflow has four ten-row checkpoints")
    require(r["shards"] == 24, "full run uses 24 bounded shards")
    require(30 <= r["command_timeout_seconds"] <= 300, "command timeout")
    require(300 <= r["job_budget_seconds"] <= 2700, "job budget")
    require(set(r["expected_counts"]) == {"ordinary", "sixHoles"}, "mode counts")
    if not r["enabled"]:
        return r
    require(re.fullmatch(r"[0-9a-f]{40}", r["source_commit"]), "immutable source commit required")
    require(re.fullmatch(r"[0-9a-f]{64}", r["manifest_sha256"]), "manifest hash required")
    directory = str(safe_path(r["source_directory"]))
    require(directory.startswith(("lemmas/E1052H3Ced9/", "verification/erdos1052/session-ced9/")),
            "packet must be inside the owned scope")
    return r


def output(name, value):
    if path := os.environ.get("GITHUB_OUTPUT"):
        with open(path, "a") as stream:
            stream.write(name + "=" + str(value) + "\n")
    print(name + "=" + str(value), flush=True)


def configure(path):
    r = request(path)
    output("enabled", str(bool(r["enabled"])).lower())
    if r["enabled"]:
        output("source_commit", r["source_commit"])
        output("source_directory", r["source_directory"])


def clean_comments(text):
    """Conservative comment stripping for the restricted, one-import-per-line packet."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            out.append("  ")
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            out.append("  ")
            i += 2
        elif depth:
            out.append("\n" if text[i] == "\n" else " ")
            i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            if j < 0:
                break
            out.append("\n")
            i = j + 1
        else:
            out.append(text[i])
            i += 1
    require(depth == 0, "unclosed block comment")
    return "".join(out)


def load_inputs(r, root):
    require(r["enabled"], "request is disabled")
    root = Path(root).resolve()
    require(git(root, "rev-parse", "HEAD") == r["source_commit"], "source checkout revision")
    packet = root / r["source_directory"]
    manifest = packet / "manifest.json"
    require(sha(manifest) == r["manifest_sha256"], "manifest digest")
    committed_manifest = git(root, "ls-tree", r["source_commit"], "--", r["source_directory"] + "/manifest.json").split()
    require(len(committed_manifest) >= 4 and committed_manifest[0:2] == ["100644", "blob"]
            and git(root, "hash-object", "--no-filters", str(manifest)) == committed_manifest[2],
            "manifest is not the pinned committed blob")
    m = json.loads(manifest.read_text())
    require(m["schema_version"] == 1 and m["session_id"] == SESSION, "manifest identity")
    require(m["target"] == r["target"], "target identity")
    modules = {}
    for entry in m["modules"]:
        name = entry["module"]
        require(MODULE.fullmatch(name) and name not in modules, "invalid/duplicate module")
        require(not name.startswith(("Init", "Lean", "Std", "Lake", "Mathlib")), "reserved module root")
        rel = name.replace(".", "/") + ".lean"
        require(entry["path"] == rel, "module path does not match its name")
        source = packet / rel
        require(source.is_file() and not source.is_symlink(), "source is not a regular file")
        require(sha(source) == entry["sha256"], "source hash: " + name)
        # The source hash alone is not evidence that these bytes belong to the pinned commit.
        repo_path = r["source_directory"] + "/" + rel
        committed = git(root, "ls-tree", r["source_commit"], "--", repo_path).split()
        require(len(committed) >= 4 and committed[0:2] == ["100644", "blob"], "uncommitted source")
        require(git(root, "hash-object", "--no-filters", str(source)) == committed[2], "working source changed")
        body = clean_comments(source.read_text())
        require(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b|#eval\b|run_cmd\b|ofReduceBool|skipKernelTC|trustLevel", body),
                "forbidden source construct: " + name)
        imports = re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)\s*$", body, re.M)
        require(body.count("import ") == len(imports), "only plain one-module imports are supported")
        require(imports == entry["imports"], "exact import list: " + name)
        require(all(x in modules or x == "Init" or x.startswith("Init.") or x == "Std" or x.startswith("Std.")
                    or x == "Lean" or x.startswith("Lean.") for x in imports), "dependency order: " + name)
        modules[name] = entry
    require("PureNumericDefault" in modules and modules["PureNumericDefault"]["sha256"] == BASE_SOURCE_SHA256,
            "the inherited exact verifier source must remain unchanged")
    frozen = (packet / modules["PureNumericDefault"]["path"]).read_text()
    def literal_array(name):
        matches = re.findall(r"\bdef\s+" + re.escape(name) + r"\s*:\s*List Nat\s*:=\s*\[([^\]]*)\]", frozen)
        require(len(matches) == 1, "frozen literal array: " + name)
        return [int(token.strip(), 0) for token in matches[0].split(",") if token.strip()]
    original_rows = {"ordinary": literal_array("ordinaryRows"), "sixHoles": literal_array("sixHoleRows")}
    original_cells = {"ordinary": sum((literal_array("ordinary" + str(i)) for i in range(22)), []),
                      "sixHoles": sum((literal_array("sixHoles" + str(i)) for i in range(2)), [])}
    require(len(original_rows["ordinary"]) == len(original_cells["ordinary"]) == 849
            and len(original_rows["sixHoles"]) == len(original_cells["sixHoles"]) == 73, "frozen table lengths")
    counts, seen = {"ordinary": 0, "sixHoles": 0}, set()
    for index, row in enumerate(m["rows"]):
        require(row["mode"] in counts and isinstance(row["base"], int) and row["base"] >= 0, "row inputs")
        require(isinstance(row["original_index"], int) and row["original_index"] >= 0, "row index")
        require(re.fullmatch(r"0x[0-9a-f]+", row["certificate"]), "literal certificate")
        require(row["module"] in modules and NAME.fullmatch(row["theorem"]), "row theorem")
        original = row["original_index"]
        require(original < len(original_rows[row["mode"]]) and original_rows[row["mode"]][original] == row["base"]
                and original_cells[row["mode"]][original] == int(row["certificate"], 16), "original literal row identity")
        key = row["mode"], row["base"]
        require(key not in seen, "duplicate row")
        seen.add(key)
        counts[row["mode"]] += 1
        require(row["id"] == f"{row['mode']}-{row['original_index']}-{row['base']}", "row identifier")
    require(counts == r["expected_counts"], "remaining row counts do not match request")
    require(math.ceil(len(m["rows"]) / r["shards"]) <= 40, "four checkpoints cannot cover the shard")
    return m, modules, packet


def selection(r, count, shard):
    if r["mode"] == "pilot":
        require(0 <= shard < min(4, count), "pilot shard")
        return [shard]
    require(0 <= shard < r["shards"], "full shard")
    return list(range(shard, count, r["shards"]))


def plan(r, root):
    m, _, _ = load_inputs(r, root)
    shards = min(4, len(m["rows"])) if r["mode"] == "pilot" else r["shards"]
    output("matrix", json.dumps({"include": [{"shard": i} for i in range(shards)]}, separators=(",", ":")))
    output("mode", r["mode"])
    output("row_count", min(4, len(m["rows"])) if r["mode"] == "pilot" else len(m["rows"]))


def bounded(argv, cwd, prefix, deadline, timeout_seconds):
    """Enforce Lean's memory budget and monitor resident memory without blocking reserved thread stacks."""
    prefix.parent.mkdir(parents=True, exist_ok=True)
    stdout, stderr = Path(str(prefix) + ".stdout"), Path(str(prefix) + ".stderr")
    budget = min(timeout_seconds, int(deadline - time.time()) - 10)
    record = {"argv": argv, "cwd": str(cwd), "started_utc": utc(), "memory_mib": MEMORY_MIB,
              "rss_limit_kib": MEMORY_MIB * 1024, "rss_poll_seconds": 0.05, "timeout_seconds": budget,
              "exit_code": None, "timed_out": False, "memory_limit_hit": False,
              "peak_sampled_rss_kib": 0, "LEAN_NUM_THREADS": "1"}
    if budget < 1:
        record["reason"] = "job budget exhausted; no process started"
        stdout.write_bytes(b"")
        stderr.write_bytes(b"")
    else:
        def limits():
            resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
            os.setsid()
        start = time.monotonic()
        with stdout.open("wb") as out, stderr.open("wb") as err:
            child = subprocess.Popen(argv, cwd=cwd, env={**os.environ, "LEAN_PATH": str(cwd), "LEAN_NUM_THREADS": "1"},
                                     stdout=out, stderr=err, preexec_fn=limits)
            while child.poll() is None:
                try:
                    status = Path(f"/proc/{child.pid}/status").read_text()
                    match = re.search(r"^VmRSS:\s+(\d+) kB$", status, re.M)
                    rss = int(match[1]) if match else 0
                    record["peak_sampled_rss_kib"] = max(record["peak_sampled_rss_kib"], rss)
                except FileNotFoundError:
                    rss = 0
                record["memory_limit_hit"] = rss > MEMORY_MIB * 1024
                record["timed_out"] = time.monotonic() - start > budget
                if record["memory_limit_hit"] or record["timed_out"]:
                    os.killpg(child.pid, signal.SIGTERM)
                    try:
                        child.wait(timeout=5)
                    except subprocess.TimeoutExpired:
                        os.killpg(child.pid, signal.SIGKILL)
                        child.wait()
                    break
                time.sleep(0.05)
            record["exit_code"] = child.returncode
        record["seconds"] = round(time.monotonic() - start, 6)
    record["stdout_sha256"], record["stderr_sha256"] = sha(stdout), sha(stderr)
    save(Path(str(prefix) + ".json"), record)
    return record, stdout, stderr


def axiom_reports(path, names):
    messages = [json.loads(line) for line in path.read_text().splitlines() if line.strip()]
    require(not any(x.get("severity") in ("error", "warning") for x in messages), "audit diagnostics")
    reports = {}
    for name in names:
        found = [" ".join(x.get("data", "").split()) for x in messages
                 if x.get("severity") == "information" and x.get("data", "").startswith("'" + name + "' ")]
        require(len(found) == 1, "missing or duplicate named axiom report: " + name)
        report = found[0]
        if report != "'" + name + "' does not depend on any axioms":
            match = re.fullmatch("'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", report)
            require(match and set(match[1].split(", ")) <= ALLOWED_AXIOMS, "forbidden axioms: " + report)
        reports[name] = report
    return reports


class Replay:
    def __init__(self, args):
        self.r = request(args.request)
        self.m, self.modules, self.packet = load_inputs(self.r, args.input)
        self.work, self.out = Path(args.work).resolve(), Path(args.out).resolve()
        self.work.mkdir(parents=True, exist_ok=True)
        self.out.mkdir(parents=True, exist_ok=True)
        self.shard = args.shard
        self.indices = selection(self.r, len(self.m["rows"]), args.shard)
        self.version = subprocess.check_output(["lean", "--version"], text=True).strip()
        require("version 4.33.1," in self.version and LEAN_COMMIT in self.version, "compiler version")
        if os.environ.get("GITHUB_ACTIONS") == "true":
            toolchain = json.loads((self.out / "toolchain.json").read_text())
            require(toolchain["verified_archive_sha256"] == LEAN_ARCHIVE_SHA256
                    and toolchain["lean_version"] == self.version, "authenticated hosted toolchain receipt")
            require(all(re.fullmatch(r"[1-9][0-9]*", os.environ.get(name, ""))
                        for name in ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT")), "hosted workflow identity")
        state = self.out / "state.json"
        binding = {"request_sha256": sha(args.request), "manifest_sha256": self.r["manifest_sha256"],
                   "source_commit": self.r["source_commit"], "shard": args.shard, "mode": self.r["mode"],
                   "lean_version": self.version, "session_id": SESSION,
                   "harness_sha256": sha(__file__), "github_run_id": os.environ.get("GITHUB_RUN_ID"),
                   "github_run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
                   "github_harness_commit": os.environ.get("GITHUB_SHA")}
        if state.exists():
            self.state = json.loads(state.read_text())
            require(self.state["binding"] == binding, "resume binding changed")
        else:
            self.state = {"binding": binding, "started_utc": utc(),
                          "deadline_epoch": time.time() + self.r["job_budget_seconds"], "modules": {}, "rows": {}}
            save(state, self.state)
        self.deadline = self.state["deadline_epoch"]

    def command(self, label, argv):
        result, stdout, stderr = bounded(argv, self.work, self.out / "logs" / label,
                                         self.deadline, self.r["command_timeout_seconds"])
        require(result["exit_code"] == 0 and not result["timed_out"] and not result["memory_limit_hit"], "command failed: " + label)
        require("sorryAx" not in stdout.read_text(errors="replace") + stderr.read_text(errors="replace"),
                "forbidden axiom in output")
        return result, stdout, stderr

    def module(self, name, new):
        if prior := self.state["modules"].get(name):
            require(prior["verified"] and all(sha(self.work / p) == h for p, h in prior["native_files"].items()),
                    "changed cached module: " + name)
            return
        entry = self.modules[name]
        for dependency in entry["imports"]:
            if dependency in self.modules:
                self.module(dependency, new)
        rel = name.replace(".", "/")
        source = self.work / (rel + ".lean")
        source.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(self.packet / entry["path"], source)
        require(not (self.work / (rel + ".olean")).exists(), "unreceipted object exists")
        record = {"module": name, "source_sha256": sha(source), "verified": False, "commands": [],
                  "dependencies": {x: self.state["modules"][x]["native_files"] for x in entry["imports"] if x in self.modules}}
        new.add(name)
        try:
            result, stdout, _ = self.command(name + ".compile", ["lean", "-j1", "-M3500", "-s65536", "--json",
                "-DElab.async=false", "-DwarningAsError=true", "-o", rel + ".olean", rel + ".lean"])
            record["commands"].append(result)
            messages = [json.loads(x) for x in stdout.read_text().splitlines() if x.strip()]
            require(not any(x.get("severity") in ("error", "warning") for x in messages), "compile diagnostics")
            result, stdout, stderr = self.command(name + ".kernel", ["leanchecker", "-v", name])
            record["commands"].append(result)
            require("replaying " + name in stdout.read_text() + stderr.read_text(), "missing independent replay marker")
            files = [p for p in source.parent.glob(source.stem + ".*") if p.is_file()]
            record["native_files"] = {str(p.relative_to(self.work)): sha(p) for p in files}
            require(rel + ".olean" in record["native_files"], "missing native object")
            record["verified"] = True
            self.state["modules"][name] = record
        finally:
            save(self.out / "modules" / (name + ".json"), record)
            save(self.out / "state.json", self.state)

    def row(self, index, new):
        row = self.m["rows"][index]
        record = {"index": index, "row": row, "verified": False, "stock_verdict": None}
        audit = "Ced9Audit" + str(index)
        try:
            self.module(row["module"], new)
            # This new theorem binds the public result to the ORIGINAL packed test, not an optimized surrogate.
            expected = f"WitegNumericInstructions.test .{row['mode']} {row['base']} {row['certificate']} = true"
            guard = audit + ".bound"
            source = (f"import {row['module']}\n\nnamespace {audit}\n"
                      f"theorem bound : {expected} := @{row['theorem']}\nend {audit}\n"
                      f"#print axioms {row['theorem']}\n#print axioms {guard}\n")
            (self.work / (audit + ".lean")).write_text(source)
            result, stdout, _ = self.command(audit + ".compile", ["lean", "-j1", "-M3500", "--json",
                "-DElab.async=false", "-DwarningAsError=true", "-o", audit + ".olean", audit + ".lean"])
            record["compile"] = result
            record["axioms"] = axiom_reports(stdout, [row["theorem"], guard])
            result, stdout, stderr = self.command(audit + ".kernel", ["leanchecker", "-v", audit])
            require("replaying " + audit in stdout.read_text() + stderr.read_text(), "guard replay marker")
            record["kernel"] = result
            record["guard_source_sha256"] = sha(self.work / (audit + ".lean"))
            record["guard_object_sha256"] = sha(self.work / (audit + ".olean"))
            record["verified"] = True
        except Exception as error:
            record["reason"] = str(error)
        finally:
            self.state["rows"][str(index)] = record
            save(self.out / "rows" / (row["id"] + ".json"), record)
            save(self.out / "state.json", self.state)
            print(json.dumps({"row": row["id"], "verified": record["verified"], "reason": record.get("reason")}), flush=True)
        return audit

    def block(self, number):
        selected = self.indices[number * 10:(number + 1) * 10]
        new, audits = set(), []
        for index in selected:
            if self.state["rows"].get(str(index), {}).get("verified"):
                continue
            audits.append(self.row(index, new))
        files = {"state.json": self.out / "state.json"}
        if (self.out / "toolchain.json").exists():
            files["toolchain.json"] = self.out / "toolchain.json"
        for folder in ("modules", "rows", "logs"):
            for path in (self.out / folder).glob("*") if (self.out / folder).exists() else []:
                files[str(path.relative_to(self.out))] = path
        for name in new | set(audits):
            source = self.work / (name.replace(".", "/") + ".lean")
            for path in source.parent.glob(source.stem + ".*"):
                if path.is_file():
                    files["native/" + str(path.relative_to(self.work))] = path
        files["manifest.json"] = self.packet / "manifest.json"
        summary = {"schema_version": 1, "session_id": SESSION, "binding": self.state["binding"],
                   "block": number, "requested_row_indices": selected,
                   "accepted_row_indices": [i for i in selected if self.state["rows"].get(str(i), {}).get("verified")],
                   "new_modules": sorted(new), "stock_verdict": None,
                   "files": {name: {"sha256": sha(path), "size": path.stat().st_size} for name, path in files.items()}}
        summary_path = self.out / f"block-{number}.json"
        save(summary_path, summary)
        with tarfile.open(self.out / f"block-{number}.tar.gz", "w:gz", compresslevel=3) as archive:
            archive.add(summary_path, arcname="bundle-index.json")
            for name, path in sorted(files.items()):
                archive.add(path, arcname=name)
        print(json.dumps({"checkpoint": number, "accepted": len(summary["accepted_row_indices"]), "requested": len(selected)}), flush=True)

    def finish(self):
        accepted = [i for i in self.indices if self.state["rows"].get(str(i), {}).get("verified")]
        summary = {"session_id": SESSION, "binding": self.state["binding"], "requested": self.indices,
                   "accepted": accepted, "complete_for_this_shard": accepted == self.indices, "stock_verdict": None}
        save(self.out / "summary.json", summary)
        print(json.dumps(summary), flush=True)
        return 0 if summary["complete_for_this_shard"] else 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("configure", "plan", "block", "finish"))
    parser.add_argument("--request", required=True)
    parser.add_argument("--input", default="inputs")
    parser.add_argument("--work", default="native")
    parser.add_argument("--out", default="result")
    parser.add_argument("--shard", type=int, default=0)
    parser.add_argument("--block", type=int, default=0)
    args = parser.parse_args()
    if args.command == "configure":
        configure(args.request)
    elif args.command == "plan":
        plan(request(args.request), args.input)
    elif args.command == "block":
        require(0 <= args.block <= 3, "block range")
        Replay(args).block(args.block)
    else:
        return Replay(args).finish()
    return 0


if __name__ == "__main__":
    sys.exit(main())
