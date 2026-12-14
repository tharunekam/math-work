#!/usr/bin/env python3
"""Inert-by-default, exact-source hosted row841 pilot/full gate.

Session sess-20261214-0600-9a73. Source-only staging and separate native replay.
Evidence conventions follow session7a76's row607 verifier and session9464's
streaming workflow. Original mathematical authorship is unchanged. No stock
Open Math Agents verdict, whole-H3 proof, or publication is produced here.
"""
from __future__ import annotations
import argparse
import base64
import datetime as dt
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import signal
import subprocess
import sys
import time
import traceback
import urllib.error
import urllib.parse
import urllib.request
import zipfile

SESSION = "sess-20261214-0600-9a73"
SCOPE = "h3_row841_segmented_completion_9a73"
CLAIM = "fc7c7b9363f64bda86d0a2c7dda67f3f5114e437"
REPO = "tharunekam/math-work"
BRANCH = "swarm/problem-Erdos1052.erdos_1052"
PREFIX = "verification/erdos1052/session-9a73/h3-compact/row-proof/hosted-gate"
WORKFLOW = ".github/workflows/erdos1052-h3-session-9a73.yml"
ROWNS = "E1052Session9a73.Row841"
ROWMOD = "lemmas." + ROWNS
TOOLCHAIN = "leanprover/lean4:v4.33.1"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ARCHIVE_SHA = "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
INSTALL_SHA = "0242d7bc6b834fedfbe0b177070793f0fb253065e2cecae06e08bfe03ca3b130"
BINARIES = {
    "lean": "e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550",
    "leanchecker": "84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0",
}
POLICY = {"lean_heap_mib": 3500, "rss_limit_mib": 3500, "rss_poll_seconds": 0.05,
          "lean_num_threads": 1, "command_timeout_seconds": 300,
          "job_budget_seconds": 2700, "host_headroom_mib": 512, "output_mib": 32}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FOUNDATION = [
    ("PureNumericDefault", "a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c"),
    ("lemmas.H3ResidualF2f3.Composition", "ce3b02f31ab334518261f09366ea86b3ce5b3bce84240d26e186d4603868739b"),
    ("lemmas.H3SegmentedF2f3.Adapter", "3b7b42499731c54f0c8129218c6cae99e75accc320ec052b31f1465f3d4cad4f"),
    ("lemmas.E1052Session9a73.Frontier", "da55bf7859144a00f274f2f4a99508871ff1d549a50602904df2ab6082d128a4"),
    (ROWMOD + ".Checkpoints", "b0a5b1a63aa409266733145798b26ce75aeba65b84d4ab2ffa67072006d2c579"),
]
PILOT_LAYOUT = [
    (ROWMOD + ".Segment060", [60]), (ROWMOD + ".Segment000", [0]),
    (ROWMOD + ".Segment119", [119]), (ROWMOD + ".Batch000", list(range(1, 9))),
]
FINAL_NAMES = [ROWNS + "." + n for n in (
    "position", "configuration_valid", "base_positive", "cutoff_gt_four",
    "denominator_positive", "initial_code", "terminal_code", "complete_frontier",
    "residual_closed", "accepted", "closed")] + [
    "E1052Session9a73.Row841Audit." + n for n in
    ("exact_original_position", "exact_original_test", "exact_original_closure")]
NAME = re.compile(r"[A-Za-z_][A-Za-z_0-9']*(?:\.[A-Za-z_][A-Za-z_0-9']*)*\Z")
FORBIDDEN = re.compile(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|ofReduceBool|skipKernelTC|trustLevel)\b")
BAD_COMMAND = re.compile(r"(?m)^\s*(?:#(?:eval|reduce|check|run|exit)\b|(?:run_cmd|initialize|builtin_initialize|elab|macro)\b)")

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def now():
    return dt.datetime.now(dt.timezone.utc).isoformat()

def binding(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}

def file_info(path):
    return binding(Path(path).read_bytes())

def save(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    temp = path.with_name(path.name + ".tmp")
    temp.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    os.replace(temp, path)

def relative(value):
    p = PurePosixPath(value)
    require(isinstance(value, str) and re.fullmatch(r"[A-Za-z0-9_./-]+", value)
            and not p.is_absolute() and ".." not in p.parts and str(p) == value,
            "unsafe or noncanonical relative path")
    return Path(*p.parts)

def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args], text=True,
                                   timeout=30).strip()

def committed(root, head, item):
    rel = item["repo_path"]
    p = root / relative(rel)
    require(p.is_file() and not p.is_symlink() and p.resolve().is_relative_to(root),
            "ordinary committed source required: " + rel)
    b = p.read_bytes()
    fields = git(root, "ls-tree", head, "--", rel).split()
    actual = binding(b)
    require(fields == ["100644", "blob", actual["git_blob"], rel],
            "working source differs from committed blob: " + rel)
    require(all(actual[k] == item[k] for k in actual), "frozen source mismatch: " + rel)
    return b

def code_only(text):
    """Mask nested Lean comments and strings; preserve line positions."""
    out = list(text)
    i, depth, string, line = 0, 0, False, False
    while i < len(text):
        pair, ch = text[i:i+2], text[i]
        if line:
            if ch == "\n":
                line = False
            else:
                out[i] = " "
        elif depth:
            if pair == "/-":
                out[i:i+2] = "  "; depth += 1; i += 1
            elif pair == "-/":
                out[i:i+2] = "  "; depth -= 1; i += 1
            elif ch != "\n":
                out[i] = " "
        elif string:
            if ch == "\\" and i + 1 < len(text):
                out[i:i+2] = "  "; i += 1
            else:
                if ch == '"':
                    string = False
                if ch != "\n":
                    out[i] = " "
        elif pair == "--":
            out[i:i+2] = "  "; line = True; i += 1
        elif pair == "/-":
            out[i:i+2] = "  "; depth = 1; i += 1
        elif ch == '"':
            out[i] = " "; string = True
        i += 1
    require(not depth and not string, "unterminated source comment/string")
    return "".join(out)

def imports_of(text):
    body = code_only(text)
    imports = re.findall(r"(?m)^\s*import\s+([A-Za-z0-9_.]+)\s*$", body)
    require(len(re.findall(r"\bimport\b", body)) == len(imports),
            "only ordinary one-module-per-line imports are supported")
    return imports

def audit_source(data, item, earlier):
    body = code_only(data.decode())
    require(not FORBIDDEN.search(body) and not BAD_COMMAND.search(body),
            "forbidden proof construct: " + item["module"])
    actual = imports_of(data.decode())
    require(actual == item["imports"], "import list differs: " + item["module"])
    require(all(x in earlier or x == "Init" or x.startswith("Init.") for x in actual),
            "unpinned/out-of-order custom import: " + item["module"])
    prints = re.findall(r"(?m)^\s*#print axioms ([A-Za-z0-9_.' ]+)\s*$", body)
    require([x.strip() for x in prints] == item.get("axiom_targets", []),
            "unexpected/missing named print command: " + item["module"])
    require(len(re.findall(r"#", body)) == len(prints), "unexpected # command")
    for name, value in re.findall(r"\bset_option\s+(warningAsError|Elab\.async|autoImplicit|relaxedAutoImplicit)\s+(\S+)", body):
        require((name, value) in {("warningAsError", "true"), ("Elab.async", "false"),
                                 ("autoImplicit", "false"), ("relaxedAutoImplicit", "false")},
                "strict compiler option overridden")
    require(not re.search(r"\bset_option\s+.*(?:trust|kernel|Kernel)", body),
            "kernel/trust option overrides are forbidden")
    return {"module": item["module"], "imports": actual, "source_scan": "passed"}

def segment_body(text):
    head = "import " + ROWMOD + ".Checkpoints\n\nnamespace " + ROWNS + "\n\n"
    tail = "\nend " + ROWNS + "\n"
    require(text.startswith(head) and text.endswith(tail), "segment/batch framing changed")
    return text[len(head):-len(tail)].strip() + "\n"

def segment_names(indices):
    return [ROWNS + "." + name + f"{i:03d}" for i in indices
            for name in ("checked", "transition")]

def axiom_reports(stdout, expected):
    messages = [json.loads(line) for line in stdout.decode().splitlines() if line.strip()]
    require(all(m.get("severity") == "information" for m in messages),
            "non-information compiler diagnostics")
    reports = {}
    for m in messages:
        text = " ".join(m.get("data", "").split())
        match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", text)
        require(match is not None, "unexpected compiler information message")
        name = match[1]
        require(name not in reports, "duplicate named axiom report")
        axioms = [] if match[2] is None else [x.strip() for x in match[2].split(",") if x.strip()]
        require(set(axioms) <= ALLOWED, "unapproved axiom report")
        reports[name] = axioms
    require(set(reports) == set(expected) and len(reports) == len(expected),
            "missing/extra named axiom reports")
    return reports

def selection(manifest, mode):
    require(manifest["schema_version"] == 1 and manifest["session_id"] == SESSION
            and manifest["scope"] == SCOPE and manifest["claim_commit"] == CLAIM,
            "manifest ownership mismatch")
    require(manifest["resource_policy"] == POLICY, "resource policy changed")
    require(manifest["allowed_axioms"] == sorted(ALLOWED), "axiom policy changed")
    require(mode in ("pilot", "full"), "unsupported stage")
    stage = manifest["stages"][mode]
    require(stage["frozen"] is True, "selected stage has not been frozen")
    foundation = manifest["foundation"]
    require([(x["module"], x["sha256"]) for x in foundation] == FOUNDATION,
            "original/generic dependency source changed")
    groups = stage["segment_modules"]
    flat = [i for x in groups for i in x["segments"]]
    expected = sorted([0, 60, 119, *range(1, 9)]) if mode == "pilot" else list(range(120))
    require(len(flat) == len(expected) and sorted(flat) == expected,
            "segment coverage is not exact and disjoint")
    if mode == "pilot":
        require([(x["module"], x["segments"]) for x in groups] == PILOT_LAYOUT,
                "pilot must test 060 first, then 000,119,and unchanged batch001..008")
    else:
        require(stage["final"]["module"] == ROWMOD + ".Final", "missing original final assembly")
        require(stage["literal_audit"]["module"] == "FinalAudit9a73"
                and stage["literal_audit"]["axiom_targets"] == FINAL_NAMES,
                "missing complete original literal audit")
    require(stage["named_audit"]["axiom_targets"] ==
            segment_names(sorted(flat)) + (FINAL_NAMES if mode == "full" else []),
            "all named theorem audits are required")
    sources = foundation + groups
    if mode == "full":
        sources += [stage["final"], stage["literal_audit"]]
    sources += [stage["named_audit"]]
    modules = [x["module"] for x in sources]
    require(len(modules) == len(set(modules)), "duplicate selected module")
    for x in sources:
        require(NAME.fullmatch(x["module"]) is not None
                and x["stage_path"] == x["module"].replace(".", "/") + ".lean",
                "module/staging path mismatch")
        require(not x["module"].startswith(("Init", "Lean", "Std", "Mathlib", "Lake")),
                "proof module shadows trusted runtime")
    require(stage["selected_source_bytes"] == sum(x["bytes"] for x in sources),
            "complete selected import-closure byte total differs")
    return stage, sources, flat

def validate_sources(control, head, manifest, mode, out=None):
    stage, sources, flat = selection(manifest, mode)
    originals = {x["index"]: x for x in manifest["original_segments"]}
    require(len(originals) == len(manifest["original_segments"]), "duplicate original reference")
    earlier, facts, source_bytes = set(), [], {}
    for item in manifest["inputs"] + [originals[i] for i in sorted(set(flat))] + sources:
        raw = committed(control, head, item)
        source_bytes[item["repo_path"]] = raw
        if out is not None:
            dest = out / "inputs" / relative(item["repo_path"])
            dest.parent.mkdir(parents=True, exist_ok=True); dest.write_bytes(raw)
    for item in sources:
        raw = source_bytes[item["repo_path"]]
        facts.append({**item, "source_audit": audit_source(raw, item, earlier)})
        earlier.add(item["module"])
    for item in stage["segment_modules"]:
        originals_text = [segment_body(source_bytes[originals[i]["repo_path"]].decode())
                          for i in item["segments"]]
        want = "\n".join(originals_text)
        got = segment_body(source_bytes[item["repo_path"]].decode())
        require(got == want, "batch declaration body differs from exact original segments")
        for i, body in zip(item["segments"], originals_text):
            require(hashlib.sha256(body.encode()).hexdigest() == originals[i]["body_sha256"],
                    "original declaration-body pin changed")
            require(re.findall(r"(?m)^theorem (\w+)", body) ==
                    [f"checked{i:03d}", f"transition{i:03d}"], "wrong segment declarations")
    if mode == "full":
        final_imports = [ROWMOD + ".Checkpoints"] + [x["module"] for x in stage["segment_modules"]]
        require(stage["final"]["imports"] == final_imports, "Final imports another presentation")
        final_text = source_bytes[stage["final"]["repo_path"]].decode()
        body = final_text[final_text.index("\n/-!"):]
        require(hashlib.sha256(body.encode()).hexdigest() == manifest["final_nonimport_sha256"],
                "Final change exceeds reviewed import-only rewrite")
    return stage, sources, facts, source_bytes

def proc_group(group):
    total, members = 0, []
    for p in Path("/proc").iterdir():
        if not p.name.isdigit():
            continue
        try:
            stat = (p / "stat").read_text(); tail = stat[stat.rindex(")") + 2:].split()
            if int(tail[2]) != group:
                continue
            status = (p / "status").read_text()
            m = re.search(r"(?m)^VmRSS:\s+(\d+)\s+kB$", status)
            if m:
                total += int(m[1]) * 1024
            members.append(int(p.name))
        except (FileNotFoundError, ProcessLookupError, PermissionError):
            continue
    return total, members

def host_facts(out):
    meminfo = Path("/proc/meminfo").read_text()
    require(re.search(r"(?m)^VmRSS:\s+\d+\s+kB$", Path("/proc/self/status").read_text()),
            "hosted RSS sampling unavailable")
    memory = {m[1]: int(m[2]) * 1024 for m in
              re.finditer(r"(?m)^(MemTotal|MemAvailable):\s+(\d+) kB$", meminfo)}
    require("MemAvailable" in memory, "missing host memory facts")
    files = {"/proc/meminfo": meminfo, "/proc/self/cgroup": Path("/proc/self/cgroup").read_text()}
    available = [memory["MemAvailable"]]
    for line in files["/proc/self/cgroup"].splitlines():
        _, controllers, rel = line.split(":", 2)
        if controllers == "":
            root, maximum, current = Path("/sys/fs/cgroup"), "memory.max", "memory.current"
        elif "memory" in controllers.split(","):
            root, maximum, current = Path("/sys/fs/cgroup/memory"), "memory.limit_in_bytes", "memory.usage_in_bytes"
        else:
            continue
        here = root / rel.lstrip("/")
        if not here.is_dir() or not here.resolve().is_relative_to(root.resolve()):
            here = root
        while True:
            values = {}
            for key in (maximum, current, "memory.events", "memory.peak", "memory.failcnt"):
                q = here / key
                if q.is_file():
                    files[str(q)] = q.read_text(); values[key] = files[str(q)].strip()
            if values.get(maximum, "max") != "max" and current in values:
                available.append(max(0, int(values[maximum]) - int(values[current])))
            if here == root:
                break
            here = here.parent
    facts = {"captured_utc": now(), "resource_policy": POLICY, "files": files,
             "effective_available_bytes": min(available),
             "required_available_bytes": (3500 + 512) * 1024 * 1024}
    save(out / "host-environment.json", facts)
    require(facts["effective_available_bytes"] >= facts["required_available_bytes"],
            "insufficient host/cgroup capacity; no proof process started")

class Recorder:
    def __init__(self, out, deadline):
        self.out, self.deadline, self.commands = out, deadline, []
    def run(self, label, argv, cwd, env):
        prefix = self.out / "logs" / f"{len(self.commands):03d}-{label}"
        prefix.parent.mkdir(parents=True, exist_ok=True)
        stdout, stderr = Path(str(prefix)+".stdout"), Path(str(prefix)+".stderr")
        sample_path = Path(str(prefix)+".resources.jsonl")
        budget = min(300.0, self.deadline - time.monotonic() - 15)
        entry = {"index": len(self.commands), "label": label, "argv": argv, "cwd": str(cwd),
                 "started_utc": now(), "timeout_seconds": max(0, budget),
                 "resource_policy": POLICY, "exit_code": None, "timed_out": False,
                 "memory_limit_hit": False, "output_limit_hit": False,
                 "sampled_group_peak_rss_bytes": 0, "wait4_peak_rss_bytes": None,
                 "status": "failed", "environment": {k:env.get(k) for k in
                    ("PATH","LEAN_PATH","LEAN_NUM_THREADS","LEAN_IMPORT_WORKERS","LANG","LC_ALL")}}
        self.commands.append(entry); save(self.out/"commands.json", self.commands)
        proc, usage, killed, started = None, None, False, time.monotonic()
        try:
            require(budget > 0, "stage budget exhausted; command not started")
            with stdout.open("wb") as so, stderr.open("wb") as se, sample_path.open("w") as samples:
                proc = subprocess.Popen(argv, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                                        stdout=so, stderr=se, start_new_session=True)
                while True:
                    rss, members = proc_group(proc.pid)
                    elapsed = time.monotonic()-started
                    entry["sampled_group_peak_rss_bytes"] = max(entry["sampled_group_peak_rss_bytes"], rss)
                    samples.write(json.dumps({"seconds":elapsed,"rss_bytes":rss,"pids":members})+"\n")
                    samples.flush()
                    entry["timed_out"] = entry["timed_out"] or elapsed > budget
                    entry["memory_limit_hit"] = entry["memory_limit_hit"] or rss > 3500*1024*1024
                    entry["output_limit_hit"] = entry["output_limit_hit"] or stdout.stat().st_size + stderr.stat().st_size > 32*1024*1024
                    pid, status, ru = os.wait4(proc.pid, os.WNOHANG)
                    if pid:
                        proc.returncode = os.waitstatus_to_exitcode(status); usage = ru
                        if any(p != proc.pid for p in members):
                            entry["failure_reason"] = "surviving subprocess"
                            try: os.killpg(proc.pid, signal.SIGKILL)
                            except ProcessLookupError: pass
                        break
                    if not killed and (entry["timed_out"] or entry["memory_limit_hit"] or entry["output_limit_hit"]):
                        os.killpg(proc.pid, signal.SIGKILL); killed = True
                    time.sleep(0.05)
                entry["exit_code"] = proc.returncode
                entry["wait4_peak_rss_bytes"] = int(usage.ru_maxrss)*1024
                entry["user_seconds"], entry["system_seconds"] = usage.ru_utime, usage.ru_stime
                entry["output_limit_hit"] = entry["output_limit_hit"] or stdout.stat().st_size + stderr.stat().st_size > 32*1024*1024
                require(entry["sampled_group_peak_rss_bytes"] <= 3500*1024*1024, "sampled group RSS ceiling failed")
                require(entry["wait4_peak_rss_bytes"] <= 3500*1024*1024, "post-exit RSS ceiling failed")
                require(not entry["output_limit_hit"], "post-exit output ceiling failed")
                require(proc.returncode == 0 and not entry.get("failure_reason")
                        and not entry["timed_out"] and not entry["memory_limit_hit"]
                        and not entry["output_limit_hit"], "command failed: "+label)
                require(time.monotonic()-started <= budget, "post-exit command time ceiling failed")
                entry["status"] = "passed"
        except BaseException as error:
            entry["failure_reason"] = str(error)
            if proc is not None and proc.returncode is None:
                try: os.killpg(proc.pid, signal.SIGKILL)
                except ProcessLookupError: pass
                try:
                    _, status, usage = os.wait4(proc.pid, 0)
                    proc.returncode = os.waitstatus_to_exitcode(status)
                    entry["exit_code"] = proc.returncode
                    entry["wait4_peak_rss_bytes"] = int(usage.ru_maxrss)*1024
                except ChildProcessError: pass
            raise
        finally:
            entry["finished_utc"], entry["elapsed_seconds"] = now(), time.monotonic()-started
            for name,path in (("stdout",stdout),("stderr",stderr),("resources",sample_path)):
                if not path.exists(): path.write_bytes(b"")
                entry[name] = {"path":str(path.relative_to(self.out)),**file_info(path)}
            save(Path(str(prefix)+".json"), entry); save(self.out/"commands.json", self.commands)
            print("ROW8419A73_COMMAND "+json.dumps(entry,sort_keys=True),flush=True)
        return entry, stdout.read_bytes(), stderr.read_bytes()

def api_json(endpoint):
    token = os.environ.get("GH_TOKEN", "")
    headers = {"Accept":"application/vnd.github+json","User-Agent":"row841-proof-gate",
               "X-GitHub-Api-Version":"2022-11-28"}
    if token: headers["Authorization"]="Bearer "+token
    req=urllib.request.Request("https://api.github.com/"+endpoint,headers=headers)
    with urllib.request.urlopen(req, timeout=30) as response:
        return json.load(response)

def require_pilot(control, head, manifest, launch, out):
    """Full mode requires authenticated success of the exact pilot input bytes."""
    pin = launch.get("accepted_pilot")
    require(isinstance(pin,dict), "full stage lacks an accepted-pilot pin")
    require(all(isinstance(pin.get(k),int) and pin[k]>0 for k in ("run_id","attempt","artifact_id")),
            "invalid pilot run/artifact identity")
    run=api_json(f"repos/{REPO}/actions/runs/{pin['run_id']}")
    artifact=api_json(f"repos/{REPO}/actions/artifacts/{pin['artifact_id']}")
    require(run["status"]=="completed" and run["conclusion"]=="success"
            and run["run_attempt"]==pin["attempt"] and run["head_branch"]==BRANCH
            and run["path"]==WORKFLOW and run["event"]=="push",
            "pilot workflow did not complete successfully")
    require(artifact["workflow_run"]["id"]==pin["run_id"] and not artifact["expired"]
            and artifact["name"]==f"row841-9a73-{pin['run_id']}-{pin['attempt']}",
            "pilot artifact identity mismatch")
    want=pin["artifact_sha256"]
    require(re.fullmatch(r"[0-9a-f]{64}",want) and artifact.get("digest")=="sha256:"+want,
            "pilot artifact immutable API digest mismatch")
    require(0<artifact["size_in_bytes"]<=512*1024*1024, "pilot artifact too large")
    imported=out/"accepted-pilot";imported.mkdir()
    save(imported/"api-run.json",run);save(imported/"api-artifact.json",artifact)
    class NoRedirect(urllib.request.HTTPRedirectHandler):
        def redirect_request(self,req,fp,code,msg,headers,newurl):
            return None
    headers={"Accept":"application/vnd.github+json","User-Agent":"row841-proof-gate"}
    token=os.environ.get("GH_TOKEN","")
    if token: headers["Authorization"]="Bearer "+token
    req=urllib.request.Request(f"https://api.github.com/repos/{REPO}/actions/artifacts/{pin['artifact_id']}/zip",headers=headers)
    try:
        urllib.request.build_opener(NoRedirect).open(req,timeout=30)
        raise RuntimeError("artifact download did not redirect")
    except urllib.error.HTTPError as error:
        require(error.code in (301,302,303,307,308),"artifact download request failed")
        location=error.headers["Location"]
    parsed=urllib.parse.urlsplit(location)
    require(parsed.scheme=="https" and parsed.hostname and not parsed.username and not parsed.password,
            "invalid artifact transport URL")
    # Never forward the GitHub Authorization header to the signed download host.
    archive=imported/"pilot.zip"
    try:
        with urllib.request.urlopen(location,timeout=60) as response, archive.open("wb") as target:
            total=0
            while block:=response.read(1024*1024):
                total+=len(block);require(total<=512*1024*1024,"artifact download exceeds bound")
                target.write(block)
    except BaseException:
        raise RuntimeError("pilot artifact transport failed") from None
    require(file_info(archive)["sha256"]==want and archive.stat().st_size==artifact["size_in_bytes"],
            "downloaded pilot artifact bytes mismatch")
    with zipfile.ZipFile(archive) as z:
        require(z.namelist().count("receipt.json")==1,"missing/duplicate pilot receipt")
        zi=z.getinfo("receipt.json");require(zi.file_size<=4*1024*1024,"oversized pilot receipt")
        raw=z.read("receipt.json")
    require(hashlib.sha256(raw).hexdigest()==pin["receipt_sha256"],"pilot receipt digest mismatch")
    (imported/"receipt.json").write_bytes(raw)
    receipt=json.loads(raw)
    require(receipt["success"] is True and receipt["mode"]=="pilot" and receipt["scope"]==SCOPE
            and receipt["control_head"]==run["head_sha"] and receipt["resource_policy"]==POLICY
            and receipt["runner_sha256"]==file_info(control/PREFIX/"verify.py")["sha256"],
            "pilot proof gate/runner identity mismatch")
    _,pilot_sources,_=selection(manifest,"pilot")
    require(receipt["verified_source_bindings"]==pilot_sources,"pilot source set changed")
    require(all(receipt["modules"][x["module"]]["verified"] for x in pilot_sources),
            "pilot contains an unverified dependency")
    require(receipt["axiom_reports"]["PilotAudit9a73"].keys()==
            dict.fromkeys(segment_names(sorted([0,60,119,*range(1,9)]))).keys(),
            "incomplete pilot named axiom gate")
    return {"run_id":pin["run_id"],"attempt":pin["attempt"],"artifact_id":pin["artifact_id"],
            "archive_sha256":want,"receipt_sha256":pin["receipt_sha256"]}

def admission(control):
    head=git(control,"rev-parse","HEAD")
    launch=json.loads((control/PREFIX/"launch.json").read_text())
    manifest=json.loads((control/PREFIX/"manifest.json").read_text())
    require(launch["schema_version"]==1 and launch["session_id"]==SESSION
            and launch["scope"]==SCOPE and type(launch["enabled"]) is bool,
            "launch identity")
    for filename in ("verify.py","export.py","install-lean.sh","prepared-workflow.yml","manifest.json"):
        item={"repo_path":PREFIX+"/"+filename,**file_info(control/PREFIX/filename)}
        committed(control,head,item)
        require(launch["pins"][filename]==item["sha256"],"launch pin mismatch: "+filename)
    require(file_info(control/WORKFLOW)["sha256"]==launch["pins"]["prepared-workflow.yml"],
            "installed workflow differs from reviewed bytes")
    require(file_info(control/PREFIX/"install-lean.sh")["sha256"]==INSTALL_SHA,"installer changed")
    if not launch["enabled"]:
        return head,launch,manifest,False
    selection(manifest,launch["mode"])
    return head,launch,manifest,True

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--control",type=Path,default=Path("control"))
    parser.add_argument("--out",type=Path,default=Path("result"))
    parser.add_argument("--configure",action="store_true")
    args=parser.parse_args()
    control,out=args.control.resolve(),args.out.resolve()
    out.mkdir(parents=True,exist_ok=True)
    receipt={"schema_version":1,"session_id":SESSION,"scope":SCOPE,"success":False,
             "status":"NOT_COMPLETED","original_row_841_proved":False,"whole_H3_proved":False,
             "stock_verdict":None,"resource_policy":POLICY,"started_utc":now(),
             "modules":{},"axiom_reports":{},
             "kernel_replay_semantics":"Separate native leanchecker process per newly built custom module; not --fresh transitive replay.",
             "workflow":{k:os.environ.get(k) for k in
                 ("GITHUB_REPOSITORY","GITHUB_SHA","GITHUB_REF","GITHUB_RUN_ID","GITHUB_RUN_ATTEMPT",
                  "GITHUB_WORKFLOW_REF","GITHUB_EVENT_NAME","RUNNER_OS","RUNNER_ARCH")}}
    tracked=None; sources=[];recorder=None;work=out/"native"
    try:
        require(control.parent==out.parent and out.name=="result","use sibling control/result")
        head,launch,manifest,enabled=admission(control)
        receipt.update(control_head=head,mode=launch["mode"],
                       runner_sha256=file_info(control/PREFIX/"verify.py")["sha256"],
                       launch_sha256=file_info(control/PREFIX/"launch.json")["sha256"],
                       manifest_sha256=file_info(control/PREFIX/"manifest.json")["sha256"])
        save(out/"receipt.json",receipt)
        if args.configure:
            if enabled:
                validate_sources(control,head,manifest,launch["mode"])
            if os.environ.get("GITHUB_OUTPUT"):
                with open(os.environ["GITHUB_OUTPUT"],"a") as f:
                    f.write("enabled="+str(enabled).lower()+"\n")
            receipt["status"]="READY" if enabled else "INERT_DISABLED"
            save(out/"admission.json",receipt)
            return 0
        require(enabled,"launch disabled; no installer or Lean execution")
        require(os.environ.get("GITHUB_ACTIONS")=="true"
                and os.environ.get("GITHUB_REPOSITORY")==REPO
                and os.environ.get("GITHUB_SHA")==head
                and os.environ.get("GITHUB_REF")=="refs/heads/"+BRANCH
                and os.environ.get("GITHUB_EVENT_NAME")=="push","hosted immutable push identity")
        require(all(re.fullmatch(r"[1-9][0-9]*",os.environ.get(k,""))
                    for k in ("GITHUB_RUN_ID","GITHUB_RUN_ATTEMPT")),"missing hosted run identity")
        require(not work.exists(),"source-only native directory must be fresh")
        work.mkdir()
        stage,sources,facts,tracked=validate_sources(control,head,manifest,launch["mode"],out)
        receipt["verified_source_bindings"]=sources
        save(out/"source-manifest.json",{"mode":launch["mode"],"sources":facts,
             "selected_source_bytes":stage["selected_source_bytes"]})
        for filename in ("verify.py","export.py","install-lean.sh","prepared-workflow.yml","launch.json","manifest.json"):
            dest=out/"harness"/filename;dest.parent.mkdir(parents=True,exist_ok=True)
            dest.write_bytes((control/PREFIX/filename).read_bytes())
        if launch["mode"]=="full":
            receipt["accepted_pilot"]=require_pilot(control,head,manifest,launch,out)
        host_facts(out)
        deadline=time.monotonic()+2700
        recorder=Recorder(out,deadline)
        install_env={"PATH":"/usr/bin:/bin","LANG":"C.UTF-8","LC_ALL":"C.UTF-8",
                     "RUNNER_TEMP":os.environ["RUNNER_TEMP"],"GITHUB_PATH":os.environ["GITHUB_PATH"]}
        recorder.run("install-lean",["bash",str(control/PREFIX/"install-lean.sh")],
                     out.parent,install_env)
        bindir=Path(os.environ["RUNNER_TEMP"])/"ced9-lean/lean-4.33.1-linux/bin"
        require({k:file_info(bindir/k)["sha256"] for k in BINARIES}==BINARIES,
                "official compiler/checker binary mismatch")
        env={"PATH":str(bindir)+":/usr/bin:/bin","LEAN_PATH":str(work),
             "LEAN_NUM_THREADS":"1","LEAN_IMPORT_WORKERS":"1","LANG":"C.UTF-8","LC_ALL":"C.UTF-8"}
        _,so,se=recorder.run("lean-version",[str(bindir/"lean"),"--version"],work,env)
        version=so.decode().strip()
        require(not se and "version 4.33.1," in version and LEAN_COMMIT in version,"compiler version mismatch")
        tc=json.loads((out/"toolchain.json").read_text())
        require(tc["verified_archive_sha256"]==ARCHIVE_SHA and tc["lean_version"]==version
                and tc["binary_sha256"]==BINARIES,"authenticated archive/runtime receipt mismatch")
        receipt["toolchain"]={"toolchain":TOOLCHAIN,"version":version,
             "compiler_commit":LEAN_COMMIT,"archive_sha256":ARCHIVE_SHA,"binary_sha256":BINARIES,
             "mathlib_loaded":False}
        save(out/"receipt.json",receipt)
        for item in sources:
            dest=work/relative(item["stage_path"]);dest.parent.mkdir(parents=True,exist_ok=True)
            dest.write_bytes(tracked[item["repo_path"]])
        flags=["--trust=0","-j1","-M3500","-DElab.async=false","-DwarningAsError=true",
               "-DautoImplicit=false","-DrelaxedAutoImplicit=false","--json"]
        for item in sources:
            name=item["module"];rel=item["stage_path"];obj=str(Path(rel).with_suffix(".olean"))
            record={"verified":False,"source":item,"compile_passed":False,"native_replay_passed":False}
            receipt["modules"][name]=record;save(out/"receipt.json",receipt)
            try:
                require(not (work/obj).exists(),"object reused without fresh source build")
                _,so,se=recorder.run(name+".source",[str(bindir/"lean"),*flags,"-o",obj,rel],work,env)
                require(not se,"source compiler stderr")
                targets=item.get("axiom_targets",[])
                reports=axiom_reports(so,targets)
                if targets:receipt["axiom_reports"][name]=reports
                record["compile_passed"]=True
                require((work/obj).is_file(),"source compiler produced no object")
                before=file_info(work/obj)
                _,so,se=recorder.run(name+".native",[str(bindir/"leanchecker"),"-v",name],work,env)
                require(not se and re.search(r"\breplaying "+re.escape(name)+r"(?:\s|$)",so.decode()),
                        "missing exact target native replay marker")
                require(before==file_info(work/obj),"native object changed during replay")
                record["native_replay_passed"]=record["verified"]=True
            finally:
                record["native_files"]={str(p.relative_to(work)):file_info(p)
                    for p in sorted((work/rel).parent.glob(Path(rel).stem+".*")) if p.is_file()}
                save(out/"modules"/(name+".json"),record);save(out/"receipt.json",receipt)
        require(all(receipt["modules"][x["module"]]["verified"] for x in sources),
                "not every custom dependency passed")
        require({k:file_info(bindir/k)["sha256"] for k in BINARIES}==BINARIES,"runtime binaries changed")
        receipt["success"]=True;receipt["status"]="PILOT_ACCEPTED" if launch["mode"]=="pilot" else "ROW841_ACCEPTED"
        receipt["original_row_841_proved"]=launch["mode"]=="full"
    except BaseException as error:
        receipt["success"]=False;receipt["status"]="FAILED";receipt["error"]=str(error)
        (out/"exception.txt").write_text(traceback.format_exc())
    finally:
        try:
            if tracked is not None:
                for rel,raw in tracked.items():
                    require((control/relative(rel)).read_bytes()==raw,"input changed during verification")
                for item in sources:
                    p=work/relative(item["stage_path"])
                    if p.exists():require(file_info(p)=={k:item[k] for k in ("bytes","sha256","git_blob")},
                                          "staged proof source changed")
            if work.exists():
                save(out/"native-manifest.json",[
                    {"path":str(p.relative_to(work)),**file_info(p)} for p in sorted(work.rglob("*")) if p.is_file()])
        except BaseException as error:
            receipt["success"]=False;receipt["status"]="FAILED";receipt["original_row_841_proved"]=False
            receipt["final_input_error"]=str(error)
        receipt["finished_utc"]=now()
        if recorder is not None:receipt["command_count"]=len(recorder.commands)
        save(out/"receipt.json",receipt)
        print("ROW8419A73_SUMMARY "+json.dumps({k:receipt.get(k) for k in ("session_id","scope","mode","status","success","control_head","original_row_841_proved","error")},sort_keys=True),flush=True)
    return 0 if receipt["success"] else 1

if __name__=="__main__":
    sys.exit(main())
