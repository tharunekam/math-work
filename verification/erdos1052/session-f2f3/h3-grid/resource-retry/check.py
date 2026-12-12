#!/usr/bin/env python3
"""One fixed failed H3 cell, with separately bounded Lean heap and sampled RSS.

Derived from ced9's exact driver edc1a7de... without changing its proof gates.
Original source/certificate/assembly credit remains with ced9. This f2f3 pilot
only changes the resource policy, selection, and provenance capture. It checks
one finite cell theorem and never reports a stock OMA verdict or full H3 proof.
"""
import argparse
import datetime as dt
import hashlib
import json
import math
import os
from pathlib import Path, PurePosixPath
import platform
import re
import resource
import shutil
import signal
import subprocess
import sys
import tarfile
import time

HERE = Path(__file__).resolve().parent
SESSION = "sess-20261211-2242-f2f3"
SOURCE_SESSION = "sess-20261211-2240-ced9"
CLAIM_COMMIT = "6a2038f8007f63bf2f71db88bef2e125ab84c65d"
SOURCE_COMMIT = "61fa3e91347285df3e135ed9ecc204f34b9a0f56"
MANIFEST_SHA256 = "bc584fd8dc3db0839f6f8ecc4d51be070a49ba76937fe02f266e5df9d8b61a04"
REQUEST_SHA256 = "d555537ab9bc18832842e6badd56e0614680971aee244bf5ff28979d938e2357"
ORIGINAL_DRIVER_SHA256 = "edc1a7def0265141d1aa27c6a5b3159e842890af9d3bb407d96e250808d98045"
INSTALLER_SHA256 = "0242d7bc6b834fedfbe0b177070793f0fb253065e2cecae06e08bfe03ca3b130"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
LEAN_ARCHIVE_SHA256 = "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
BASE_SOURCE_SHA256 = "a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c"
LEAN_HEAP_MIB = 5000
RSS_LIMIT_MIB = 5500
RESOURCE_POLICY = {"lean_heap_mib": LEAN_HEAP_MIB, "rss_limit_mib": RSS_LIMIT_MIB,
                   "rss_poll_seconds": 0.05, "lean_num_threads": 1,
                   "command_timeout_seconds": 300, "job_budget_seconds": 2700,
                   "host_headroom_mib": 512}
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
    require(sha(path) == REQUEST_SHA256, "the original full request must remain byte-identical")
    r = json.loads(Path(path).read_text())
    require(r["schema_version"] == 1 and r["session_id"] == SOURCE_SESSION, "request identity")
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


def launch():
    """Separate, initially inert activation; no edit of the original request."""
    value = json.loads((HERE / "launch.json").read_text())
    require(value["schema_version"] == 1 and value["session_id"] == SESSION
            and value["claim_commit"] == CLAIM_COMMIT, "launch ownership")
    require(type(value["enabled"]) is bool, "explicit activation boolean")
    require(value["source_commit"] == SOURCE_COMMIT
            and value["manifest_sha256"] == MANIFEST_SHA256, "launch source pins")
    require(value["original_request_sha256"] == REQUEST_SHA256
            and sha(HERE / "request.json") == REQUEST_SHA256, "launch request pin")
    require(value["selection_sha256"] == sha(HERE / "selection.json"), "launch selection pin")
    require(value["driver_sha256"] == sha(__file__), "launch retry driver pin")
    require(value["installer_sha256"] == INSTALLER_SHA256
            and sha(HERE / "install-lean.sh") == INSTALLER_SHA256, "unchanged authenticated installer")
    return value


def retry_plan(r, manifest=None, modules=None):
    """Bind the one unaccepted row to its preserved, authenticated old failure."""
    launch()
    p = json.loads((HERE / "selection.json").read_text())
    require(p["schema_version"] == 1 and p["session_id"] == SESSION
            and p["source_session_id"] == SOURCE_SESSION and p["claim_commit"] == CLAIM_COMMIT,
            "selection ownership")
    require(p["kind"] == "single_failed_row_memory_pilot"
            and p["requested_row_indices"] == [539] and len(p["rows"]) == 1,
            "this claim authorizes exactly packet row 539")
    require(p["resources"] == RESOURCE_POLICY and not p["automatic_escalation"],
            "fixed, non-escalating resource policy")
    require(p["stock_verdict"] is None and p["whole_H3_proved"] is False,
            "research cell scope only")
    require(p["source_commit"] == r["source_commit"] == SOURCE_COMMIT
            and p["manifest_sha256"] == r["manifest_sha256"] == MANIFEST_SHA256
            and p["original_request_sha256"] == REQUEST_SHA256
            and p["source_directory"] == r["source_directory"], "selection source binding")
    require(r["mode"] == "full" and r["expected_counts"] == {"ordinary": 772, "sixHoles": 70}
            and r["command_timeout_seconds"] == RESOURCE_POLICY["command_timeout_seconds"]
            and r["job_budget_seconds"] == RESOURCE_POLICY["job_budget_seconds"],
            "original full packet and time gates")
    item = p["rows"][0]
    require(item["index"] == 539 and item["row"]["id"] == "ordinary-334-12113"
            and item["row"]["module"] == "CellOrdinary12113"
            and item["module"]["sha256"] == "174bdd9b508ed9c685cbf564da845842a323bff3d6b3ff2d8e658e1a14adb892",
            "fixed pilot row identity")
    archive = item["prior_archive"]
    path = HERE / str(safe_path(archive["path"]))
    require(sha(path) == archive["sha256"] == "0af3733aa4a9dbd96ed796a05a0c01e675e08c7650fea524631d065469d780e3"
            and path.stat().st_size == archive["bytes"], "original failure archive identity")
    api = item["prior_artifact"]
    require(api["id"] == 16585471028 and api["name"] == "ced9-cells-48903108619-1-s11-b3"
            and api["workflow_run"]["id"] == 48903108619
            and api["workflow_run"]["head_sha"] == "9eee0c6a668a7fce60dcb20dd825661bd184fa5c"
            and api["digest"] == "sha256:3aa32e0997ee7f1541e4390b8dde06e63a77f2e36a94ec53184e3e8dfde6db15",
            "original authenticated API artifact identity")
    with tarfile.open(path, "r:gz") as old:
        names = old.getnames()
        require(len(names) == len(set(names)), "duplicate original archive member")
        index = json.load(old.extractfile("bundle-index.json"))
        raw = {}
        for name, rec in item["prior_members"].items():
            safe_path(name)
            require(index["files"][name] == rec, "original member index binding")
            member = old.getmember(name)
            require(member.isfile() and not member.issym(), "regular original evidence member")
            raw[name] = old.extractfile(member).read()
            require(len(raw[name]) == rec["size"]
                    and hashlib.sha256(raw[name]).hexdigest() == rec["sha256"],
                    "original failure member digest")
    state = json.loads(raw["state.json"])
    prior = item["prior_binding"]
    require(state["binding"] == prior and prior["source_commit"] == SOURCE_COMMIT
            and prior["manifest_sha256"] == MANIFEST_SHA256
            and prior["request_sha256"] == REQUEST_SHA256
            and prior["harness_sha256"] == ORIGINAL_DRIVER_SHA256
            and prior["github_run_id"] == "48903108619" and prior["github_run_attempt"] == "1"
            and prior["shard"] == 11, "original run and source binding")
    row = state["rows"]["539"]
    require(row == json.loads(raw["rows/ordinary-334-12113.json"])
            and row["index"] == 539 and row["row"] == item["row"]
            and row["verified"] is False and row["stock_verdict"] is None,
            "retry requires a recorded unaccepted row")
    command = json.loads(raw["logs/CellOrdinary12113.compile.json"])
    require(command["exit_code"] == -15 and command["memory_limit_hit"] is True
            and command["timed_out"] is False and command["memory_mib"] == 3500
            and command["rss_limit_kib"] == 3584000, "original guard-triggered resource failure")
    for stream in ("stdout", "stderr"):
        data = raw["logs/CellOrdinary12113.compile." + stream]
        require(not data and hashlib.sha256(data).hexdigest() == command[stream + "_sha256"],
                "preserved original empty failure streams")
    frozen = json.loads(raw["manifest.json"])
    require(hashlib.sha256(raw["manifest.json"]).hexdigest() == MANIFEST_SHA256,
            "unchanged full original manifest")
    if manifest is not None:
        require(manifest == frozen, "full source checkout manifest differs from original failure")
    else:
        manifest = frozen
    if modules is None:
        modules = {m["module"]: m for m in manifest["modules"]}
    require(len(manifest["rows"]) == 842 and manifest["rows"][539] == item["row"]
            and modules[item["row"]["module"]] == item["module"],
            "literal certificate and theorem identity against the full manifest")
    return p


def host_environment(out, filename="host-environment.json", enforce=True):
    """Record only selected hardware/cgroup facts; never dump the environment."""
    facts = {"schema_version": 1, "session_id": SESSION, "captured_utc": utc(),
             "platform": platform.system(), "machine": platform.machine(),
             "cpu_count": os.cpu_count(), "resource_policy": RESOURCE_POLICY,
             "runner_os": os.environ.get("RUNNER_OS"), "runner_arch": os.environ.get("RUNNER_ARCH"),
             "files": {}}
    for name in ("/proc/meminfo", "/proc/self/cgroup"):
        facts["files"][name] = Path(name).read_text()
    mem = {m[1]: int(m[2]) * 1024 for m in
           re.finditer(r"^(MemTotal|MemAvailable):\s+(\d+) kB$", facts["files"]["/proc/meminfo"], re.M)}
    require("MemTotal" in mem and "MemAvailable" in mem, "Linux memory facts required")
    limits = [mem["MemAvailable"]]
    roots = []
    for line in facts["files"]["/proc/self/cgroup"].splitlines():
        _, controllers, relative = line.split(":", 2)
        if controllers == "":
            roots.append((Path("/sys/fs/cgroup"), relative, "memory.max", "memory.current"))
        elif "memory" in controllers.split(","):
            roots.append((Path("/sys/fs/cgroup/memory"), relative, "memory.limit_in_bytes", "memory.usage_in_bytes"))
    for root, relative, max_name, current_name in roots:
        current = root / relative.lstrip("/")
        if not current.is_dir() or not current.resolve().is_relative_to(root.resolve()):
            current = root
        while True:
            values = {}
            for name in (max_name, current_name, "memory.events", "memory.high", "memory.peak", "memory.failcnt"):
                path = current / name
                if path.is_file():
                    value = path.read_text()
                    facts["files"][str(path)] = value
                    values[name] = value.strip()
            maximum, used = values.get(max_name), values.get(current_name)
            if maximum and maximum != "max" and used:
                limits.append(max(0, int(maximum) - int(used)))
            if current == root:
                break
            current = current.parent
    required = (RSS_LIMIT_MIB + RESOURCE_POLICY["host_headroom_mib"]) * 1024 * 1024
    facts.update(memtotal_bytes=mem["MemTotal"], memavailable_bytes=mem["MemAvailable"],
                 effective_available_bytes=min(limits), required_available_bytes=required,
                 capacity_ok=min(limits) >= required)
    save(Path(out) / filename, facts)
    if enforce:
        require(facts["capacity_ok"], "insufficient measured host/cgroup memory; no proof process started")
    return facts


def preserve_inputs(out):
    out = Path(out)
    for name in ("check.py", "request.json", "selection.json", "launch.json", "install-lean.sh",
                 "evidence/original-s11-block-3.tar.gz"):
        dest = out / "inputs" / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(HERE / name, dest)


def output(name, value):
    if path := os.environ.get("GITHUB_OUTPUT"):
        with open(path, "a") as stream:
            stream.write(name + "=" + str(value) + "\n")
    print(name + "=" + str(value), flush=True)


def configure(path):
    r = request(path)
    l = launch()
    retry_plan(r)
    output("enabled", str(l["enabled"]).lower())
    if l["enabled"]:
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
    require(m["schema_version"] == 1 and m["session_id"] == SOURCE_SESSION, "manifest identity")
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
    p = retry_plan(r)
    require(count == 842 and shard == 0, "exactly one retry shard over the unchanged full packet")
    return p["requested_row_indices"]


def plan(r, root):
    m, modules, _ = load_inputs(r, root)
    retry_plan(r, m, modules)
    output("matrix", json.dumps({"include": [{"shard": 0}]}, separators=(",", ":")))
    output("mode", "failed-row-memory-pilot")
    output("row_count", 1)
    output("row_indices", "[539]")


def bounded(argv, cwd, prefix, deadline, timeout_seconds):
    """Enforce Lean's memory budget and monitor resident memory without blocking reserved thread stacks."""
    prefix.parent.mkdir(parents=True, exist_ok=True)
    stdout, stderr = Path(str(prefix) + ".stdout"), Path(str(prefix) + ".stderr")
    budget = min(timeout_seconds, int(deadline - time.time()) - 10)
    record = {"argv": argv, "cwd": str(cwd), "started_utc": utc(),
              "lean_heap_mib": LEAN_HEAP_MIB if f"-M{LEAN_HEAP_MIB}" in argv else None,
              "rss_limit_mib": RSS_LIMIT_MIB, "rss_limit_kib": RSS_LIMIT_MIB * 1024,
              "rss_poll_seconds": 0.05, "timeout_seconds": budget,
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
                record["memory_limit_hit"] = rss > RSS_LIMIT_MIB * 1024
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
        require(launch()["enabled"], "retry launch is disabled")
        self.m, self.modules, self.packet = load_inputs(self.r, args.input)
        self.retry = retry_plan(self.r, self.m, self.modules)
        self.work, self.out = Path(args.work).resolve(), Path(args.out).resolve()
        self.work.mkdir(parents=True, exist_ok=True)
        self.out.mkdir(parents=True, exist_ok=True)
        preserve_inputs(self.out)
        host = json.loads((self.out / "host-environment.json").read_text())
        require(host["capacity_ok"] is True and host["resource_policy"] == RESOURCE_POLICY,
                "measured pre-proof host capacity gate")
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
                   "source_commit": self.r["source_commit"], "shard": args.shard, "mode": "failed-row-memory-pilot",
                   "original_mode": self.r["mode"], "source_session_id": SOURCE_SESSION,
                   "selection_sha256": sha(HERE / "selection.json"), "launch_sha256": sha(HERE / "launch.json"),
                   "resource_policy": RESOURCE_POLICY, "selected_indices": self.indices,
                   "host_environment_sha256": sha(self.out / "host-environment.json"),
                   "original_failure_archive_sha256": self.retry["rows"][0]["prior_archive"]["sha256"],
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
            result, stdout, _ = self.command(name + ".compile", ["lean", "-j1", f"-M{LEAN_HEAP_MIB}", "-s65536", "--json",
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
            result, stdout, _ = self.command(audit + ".compile", ["lean", "-j1", f"-M{LEAN_HEAP_MIB}", "--json",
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
        require(number == 0, "single-row pilot has one block only")
        selected = self.indices[number * 10:(number + 1) * 10]
        new, audits = set(), []
        for index in selected:
            if self.state["rows"].get(str(index), {}).get("verified"):
                continue
            audits.append(self.row(index, new))
        host_environment(self.out, "host-after-block.json", enforce=False)
        files = {"state.json": self.out / "state.json"}
        for path in (self.out / "inputs").rglob("*"):
            if path.is_file():
                files[str(path.relative_to(self.out))] = path
        for name in ("host-environment.json", "host-after-block.json"):
            files[name] = self.out / name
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
    parser.add_argument("command", choices=("configure", "plan", "host", "block", "finish"))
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
    elif args.command == "host":
        retry_plan(request(args.request))
        require(launch()["enabled"], "retry launch is disabled")
        preserve_inputs(args.out)
        host_environment(args.out)
    elif args.command == "block":
        require(args.block == 0, "single-row pilot block range")
        Replay(args).block(args.block)
    else:
        return Replay(args).finish()
    return 0


if __name__ == "__main__":
    sys.exit(main())
