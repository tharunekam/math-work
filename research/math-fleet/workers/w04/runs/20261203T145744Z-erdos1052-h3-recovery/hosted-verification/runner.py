#!/usr/bin/env python3
"""Restore, prebuild prerequisites, and check the one fixed W04 recovery on a fresh GitHub runner."""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import stat
import subprocess
import sys
import time

TARGET = "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H3.R1.H2.R1.H3"
PROOF = "proofs/" + TARGET + ".lean"
SOURCE = "c1b93e13b996fa2ab6e5442e7478d5fcfad9d9d500759775fd67fa9137f20360"
BLOB = "842159e2f3c82cd74ea028bdf4c43f8f0d5d7acf"
CHECKER = "28dd2e8934f27c1029a5b8a24637c8c8082c22171a6688e9ca36c373f9854fcf"
FC = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MANIFEST = "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9"
ROOT_MODULE = "FormalConjectures.ErdosProblems.«1052»"
LEAN_COMPILER = "e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550"
ROOT_LEAN = "FormalConjectures/ErdosProblems/1052.lean"
ROOT_SOURCE = "f845b976f10ea528f28b6b561b7d074fd76d34734cd5eeb77e3b7dee8397e1d4"
# Original canonical root followed by five successive, merged reductions.
REDUCTIONS = dict(zip(
    ["reductions/" + TARGET[:m.end()] + ".lean" for m in re.finditer(r"\.R\d+(?=\.)", TARGET)],
    ["10c01c7ff558c9e08596993653aaa0a764ad4189", "9a775dfe13dc1cb9b6a25ce9198272af8b55f882",
     "dd8a4a6af2d243cac340f70e7afbbe40cb9192bb", "eaa695babe043efe5a4fb726d94463e9f0ba627d",
     "f691465dd41bff8dc8aa4f7650f8eeb3886b1a96", "79cfc7fb5976ff4ead8b3f1fd9e04758c11f7b2b"],
    strict=True))
MODULES = ["OMAReductions.R_" + re.sub("[^A-Za-z0-9]", "_", Path(p).stem) for p in REDUCTIONS]
EXPECTED = "OMA." + MODULES[-1].split(".", 1)[1] + ".H3"
ALLOW = {"propext", "Classical.choice", "Quot.sound"}
LANE = "research/math-fleet/workers/w04/runs/20261203T145744Z-erdos1052-h3-recovery/hosted-verification"
WORKFLOW = ".github/workflows/w04-erdos1052-h3-verify.yml"
PACKET = Path(__file__).resolve().parent
UPSTREAM = "https://github.com/lefttosolve2/open-math-agents.git"


def require(ok, why):
    if not ok:
        raise ValueError(why)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def file_hash(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def git_object(kind, raw):
    return hashlib.sha1(kind.encode() + b" " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def utc():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def write_json(name, obj):
    (results / name).write_text(json.dumps(obj, indent=2) + "\n")


def git(repo, *args, data=None, local=True):
    config = ["-c", "protocol.allow=never"] if local else [
        "-c", "protocol.allow=never", "-c", "protocol.https.allow=always", "-c", "credential.helper="]
    command = ["git", "-c", "core.hooksPath=/dev/null", *config, "-C", str(repo), *args]
    env = dict(clean_env, GIT_NO_LAZY_FETCH="1" if local else "0")
    return subprocess.check_output(command, input=data, env=env)


def text(repo, *args):
    return git(repo, *args).decode("ascii").strip()


def packet_file(name, limit):
    path = PACKET / name
    require(stat.S_ISREG(path.lstat().st_mode) and path.stat().st_size <= limit,
            "Invalid packet file " + name)
    return path.read_bytes()


def read_packet():
    r = json.loads(packet_file("request.json", 4096))
    needed = {"schema", "approved_for_verification", "target", "head_sha", "parent_sha", "tree_sha",
              "commit_raw_sha256", "inputs_sha256", "runner_sha256", "workflow_sha256"}
    require(set(r) == needed and r["schema"] == 1 and r["approved_for_verification"] is True
            and r["target"] == TARGET, "A reviewed, enabled request for this exact target is required")
    for key in needed - {"schema", "approved_for_verification", "target"}:
        size = 40 if key.endswith("_sha") else 64
        require(isinstance(r[key], str) and re.fullmatch("[0-9a-f]{%d}" % size, r[key]), "Missing pin " + key)
    require(file_hash(Path(__file__)) == r["runner_sha256"], "Runner differs from request")
    evidence = workspace / "evidence"
    workflow = git(evidence, "show", event_sha + ":" + WORKFLOW)
    require(digest(workflow) == r["workflow_sha256"], "Triggering workflow differs from request")
    manifest = packet_file("inputs.json", 500_000)
    commit = packet_file("commit.raw", 64_000)
    source = packet_file("proof.lean", 8318)
    require(digest(manifest) == r["inputs_sha256"] and digest(commit) == r["commit_raw_sha256"],
            "Raw commit or manifest digest differs")
    require(len(source) == 8318 and digest(source) == SOURCE and git_object("blob", source) == BLOB,
            "Historical proof identity differs")
    require(git_object("commit", commit) == r["head_sha"], "Raw Git commit object identity differs")
    headers = commit.split(b"\n\n", 1)[0].splitlines()
    for field, values in [("tree", [r["tree_sha"]]), ("parent", [r["parent_sha"]])]:
        require([h.split(b" ", 1)[1].decode() for h in headers if h.startswith(field.encode() + b" ")] == values,
                "Candidate raw Git headers differ: " + field)
    m = json.loads(manifest)
    require(set(m) == {"head_sha", "tree_sha", "parents", "files"} and
            (m["head_sha"], m["tree_sha"], m["parents"]) == (r["head_sha"], r["tree_sha"], [r["parent_sha"]]),
            "Manifest is not bound to the requested commit")
    return r, m, commit, source


def path_entries(repo, rev, *paths):
    rows = {}
    for entry in git(repo, "ls-tree", "-r", "-z", rev, "--", *paths).split(b"\0"):
        if not entry:
            continue
        info, raw = entry.split(b"\t", 1)
        mode, kind, oid = info.decode().split()
        require(kind == "blob" and mode in {"100644", "100755"}, "Unexpected entry under selected paths")
        rows[raw.decode()] = (mode, oid)
    return rows


def snapshot(req, manifest):
    head = req["head_sha"]
    require(text(checkout, "rev-parse", "HEAD") == head and text(checkout, "rev-parse", "HEAD^{tree}") == req["tree_sha"],
            "Execution HEAD/tree differs")
    require(subprocess.run(["git", "-C", checkout, "symbolic-ref", "-q", "HEAD"],
                           env=clean_env, capture_output=True).returncode == 1, "Expected detached HEAD")
    require(not git(checkout, "status", "--porcelain=v1", "--untracked-files=all"), "Execution checkout is dirty")
    blobs = path_entries(checkout, head, "tools", "data", PROOF, *REDUCTIONS)
    require(all(blobs.get(k) == ("100644", v) for k, v in REDUCTIONS.items()), "Canonical prerequisite SHA differs")
    require(blobs.get(PROOF) == ("100644", BLOB), "Exact proof path/mode differs")
    actual = set()
    for directory, subdirs, files in os.walk(checkout):
        if Path(directory) == checkout:
            subdirs.remove(".git")
        for subdir in subdirs:
            require(not (Path(directory) / subdir).is_symlink(), "Unexpected directory symlink")
        actual.update(str((Path(directory) / name).relative_to(checkout)) for name in files)
    require(actual == set(blobs), "Physical input set differs from complete canonical selections")
    checked = []
    for name, (mode, oid) in sorted(blobs.items()):
        path = checkout / name
        st = path.lstat()
        require(stat.S_ISREG(st.st_mode) and ("100755" if st.st_mode & 0o111 else "100644") == mode,
                "Physical file type or mode differs: " + name)
        raw = path.read_bytes()
        require(git_object("blob", raw) == oid, "Physical bytes differ: " + name)
        checked.append(dict(path=name, mode=mode, git_blob=oid, bytes=len(raw), sha256=digest(raw)))
    require(checked == manifest["files"], "Pinned file manifest and materialized canonical inputs differ")
    require(file_hash(checkout / "tools/check.sh") == CHECKER, "Stock checker changed; new review required")
    require(json.loads((checkout / "data/catalog.json").read_bytes())["meta"]["upstreamCommit"] == FC, "FC pin differs")
    return {"head_sha": head, "tree_sha": req["tree_sha"], "parents": [req["parent_sha"]], "files": checked}


def canonical_ancestry(parent):
    history = work / "canonical-history"
    history.mkdir()
    git(history, "init", "--bare", "--quiet")
    ref = git(history, "ls-remote", UPSTREAM, "refs/heads/main", local=False).decode().split()
    require(len(ref) == 2 and ref[1] == "refs/heads/main" and re.fullmatch("[0-9a-f]{40}", ref[0]),
            "Canonical main did not advertise an exact tip")
    tip = ref[0]
    if tip != parent:
        git(history, "fetch", "--no-tags", "--depth=256", "--filter=tree:0", UPSTREAM, tip, local=False)
        # Require positive ancestry evidence. An older parent outside this bounded window needs a fresh request.
        git(history, "merge-base", "--is-ancestor", parent, tip)
    write_json("canonical-parent.json", {"at": utc(), "candidate_parent": parent,
               "observed_upstream_main": tip, "is_ancestor": True, "history_depth_limit": 256})


def restore(req, manifest, raw, proof):
    canonical_ancestry(req["parent_sha"])
    checkout.mkdir()
    git(checkout, "init", "--quiet")
    git(checkout, "remote", "add", "origin", UPSTREAM)
    git(checkout, "config", "remote.origin.promisor", "true")
    git(checkout, "config", "remote.origin.partialclonefilter", "blob:none")
    git(checkout, "fetch", "--no-tags", "--depth=1", "--filter=blob:none", "origin", req["parent_sha"], local=False)
    base = req["parent_sha"]
    require(not path_entries(checkout, base, PROOF), "Canonical parent already has this exact proof")
    # Reject ambiguous normalized module names in the full upstream reductions/namespace.
    aliases = {name.split(".", 1)[1]: [] for name in MODULES}
    for path in path_entries(checkout, base, "reductions"):
        module = "R_" + re.sub("[^A-Za-z0-9]", "_", Path(path).stem)
        if module in aliases:
            aliases[module].append(path)
    require(all(aliases[n.split(".", 1)[1]] == [path] for n, path in zip(MODULES, REDUCTIONS)),
            "Required reduction module is missing or ambiguous at the canonical parent")
    patterns = ["/tools/", "/data/", "/" + PROOF, *("/" + path for path in REDUCTIONS)]
    git(checkout, "config", "core.sparseCheckout", "true")
    git(checkout, "config", "core.sparseCheckoutCone", "false")
    (checkout / ".git/info/sparse-checkout").write_text("\n".join(patterns) + "\n")
    git(checkout, "read-tree", base)
    require(git(checkout, "hash-object", "-w", "--stdin", data=proof).decode().strip() == BLOB, "Git proof blob differs")
    git(checkout, "update-index", "--add", "--cacheinfo", "100644," + BLOB + "," + PROOF)
    require(text(checkout, "write-tree", "--missing-ok") == req["tree_sha"], "One-file tree differs")
    require(git(checkout, "hash-object", "-w", "-t", "commit", "--stdin", data=raw).decode().strip() == req["head_sha"],
            "Restored commit hash differs")
    git(checkout, "checkout", "--detach", "--force", req["head_sha"], local=False)
    require(text(checkout, "diff-tree", "--no-commit-id", "--name-status", "--no-renames", "-r", base, req["head_sha"])
            == "A\t" + PROOF, "Candidate differs beyond the one expected new proof")
    (checkout / "statements").mkdir(exist_ok=True)
    write_json("inputs-restored.json", snapshot(req, manifest))
    write_json("request-observed.json", req)
    (results / "candidate-commit.raw").write_bytes(raw)
    lint = json.loads(subprocess.check_output([sys.executable, "-I", "tools/lint.py", PROOF, "data/catalog.json"],
                                              cwd=checkout, env=clean_env))
    require(lint.get("ok") is True and lint.get("target") == EXPECTED and lint.get("theorem") == "OMA.solution"
            and lint.get("imports") == MODULES[-1] and lint.get("prerequisite") == next(reversed(REDUCTIONS)),
            "Stock lint did not bind the registered H3 type")
    write_json("lint.json", lint)


def runtime(configured=True):
    tracked = set(git(formal, "diff", "--name-only", "-z", "HEAD").decode().split("\0")) - {""}
    require(tracked <= ({"lakefile.toml"} if configured else set()), "Tracked Formal Conjectures sources differ")
    require(text(formal, "rev-parse", "HEAD") == FC and file_hash(formal / ROOT_LEAN) == ROOT_SOURCE,
            "Pinned Formal Conjectures source differs")
    require((formal / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1", "Toolchain differs")
    require(file_hash(Path(shutil.which("lean", path=clean_env["PATH"]))) == LEAN_COMPILER, "Lean binary differs")
    manifest = formal / "lake-manifest.json"
    require(file_hash(manifest) == MANIFEST, "Formal Conjectures Lake manifest differs")
    revisions = {}
    for package in json.loads(manifest.read_bytes())["packages"]:
        name = package["name"]
        project = formal / ".lake/packages" / name
        revisions[name] = text(project, "rev-parse", "HEAD")
        require(revisions[name] == package["rev"], "Lake fetched a different revision for " + name)
        require(not git(project, "diff", "--name-only", "HEAD"), "Tracked package source changed for " + name)
    return {"formal_conjectures": FC, "lake_manifest_sha256": MANIFEST, "lean_binary_sha256": LEAN_COMPILER,
            "packages": revisions, "external_root_source_sha256": ROOT_SOURCE}


def stage_runtime_config():
    # Lift the exact stock configure_library function from the already hash-pinned script.
    # Its implementation creates the same private lakefile entries that the stock check will use.
    stock = (checkout / "tools/check.sh").read_text()
    fragment = stock.split("\nconfigure_library() {\n", 1)[1].split("\n}\n", 1)[0]
    script = 'set -eu\nROOT=$1\nconfigure_library() {\n' + fragment + '\n}\n'
    script += 'configure_library reductions OMAReductions\nconfigure_library statements OMAStatements\n'
    subprocess.run(["bash", "-c", script, "stock-stage", str(checkout)], cwd=formal, env=clean_env, check=True)
    subprocess.run(["timeout", "60", "lean", "--run", str(checkout / "tools/oma_stage.lean"),
                    str(checkout), MODULES[-1]], cwd=formal, env=clean_env, check=True)


def sources_and_builds(require_outputs):
    staged = {}
    for src, module in zip(REDUCTIONS, MODULES):
        rel = Path(*module.split("."))
        lean = formal / rel.with_suffix(".lean")
        require(lean.is_file() and not lean.is_symlink() and lean.read_bytes() == (checkout / src).read_bytes(),
                "Staged reduction differs from upstream source: " + src)
        row = {"module": module, "source": src, "git_blob": REDUCTIONS[src], "source_sha256": file_hash(lean)}
        for suffix in (".olean", ".trace"):
            path = formal / ".lake/build/lib/lean" / rel.with_suffix(suffix)
            require(not require_outputs or (path.is_file() and not path.is_symlink() and path.stat().st_size),
                    "Missing genuine Lake output: " + str(path))
            row[suffix[1:] + "_sha256"] = file_hash(path) if path.is_file() else None
        trace_path = formal / ".lake/build/lib/lean" / rel.with_suffix(".trace")
        if trace_path.is_file():
            require(json.loads(trace_path.read_bytes()).get("synthetic") is False, "Synthetic/missing trace flag: " + src)
            row["trace_synthetic"] = False
        staged[src] = row
    return staged


def resources():
    return {"at": utc(), "free_bytes": shutil.disk_usage(work).free,
            "memavailable": next((x for x in Path("/proc/meminfo").read_text().splitlines()
                                  if x.startswith("MemAvailable:")), None),
            "cgroup_memory_events": (Path("/sys/fs/cgroup/memory.events").read_text()
                                     if Path("/sys/fs/cgroup/memory.events").is_file() else None)}


def fill_cache():
    cache_dir = work / "downloads/mathlib-transient"
    require(Path(os.environ["MATHLIB_CACHE_DIR"]).resolve() == cache_dir, "Unexpected cache download directory")
    start = resources()
    lowest_disk = start["free_bytes"]
    lowest_ram = None
    reason = None
    env = dict(clean_env, MATHLIB_CACHE_DIR=str(cache_dir), MATHLIB_NO_CACHE_ON_UPDATE="1")
    with (results / "cache-get.log").open("wb") as log:
        cmd = ["timeout", "--kill-after=30", "3000", "lake", "exe", "cache", "get"]
        proc = subprocess.Popen(cmd, cwd=formal, env=env, stdout=log, stderr=subprocess.STDOUT, start_new_session=True)
        while proc.poll() is None:
            disk = shutil.disk_usage(work).free
            ram_kib = int(next(x for x in Path("/proc/meminfo").read_text().splitlines()
                               if x.startswith("MemAvailable:")).split()[1])
            lowest_disk = min(lowest_disk, disk)
            lowest_ram = ram_kib if lowest_ram is None else min(lowest_ram, ram_kib)
            if disk < 900_000_000 or ram_kib < 1_000_000:
                reason = "Cache restore crossed the reserved disk or RAM margin"
                os.killpg(proc.pid, signal.SIGTERM)
                try:
                    proc.wait(timeout=15)
                except subprocess.TimeoutExpired:
                    os.killpg(proc.pid, signal.SIGKILL)
                break
            try:
                proc.wait(timeout=3)
            except subprocess.TimeoutExpired:
                pass
        code = proc.wait()
    write_json("cache-get.json", {"started": start, "finished": resources(), "exit_code": code,
               "minimum_sampled_disk_bytes": lowest_disk, "minimum_sampled_memavailable_kib": lowest_ram,
               "resource_stop": reason})
    require(code == 0 and not reason, reason or f"Public cache setup exited {code}")


def prebuild(req, manifest):
    snapshot(req, manifest)
    pin = runtime(configured=False)
    require(not (formal / "OMAReductions").exists(), "Fresh job already has staged reductions")
    require(not (formal / ".lake/build/lib/lean/OMAReductions").exists(), "Found preexisting reduction outputs")
    stage_runtime_config()
    before = sources_and_builds(False)
    require(all(row["olean_sha256"] is None and row["trace_sha256"] is None for row in before.values()),
            "Merged reductions must start from sources only")
    write_json("runtime-before.json", dict(pins=pin, staged=before, resources=resources()))
    for label, mod, seconds in [("formal-root", ROOT_MODULE, 1500),
                                ("middle-reduction", MODULES[2], 3600), ("leaf-reduction", MODULES[-1], 3600)]:
        started = time.monotonic()
        moment = resources()
        with (results / (label + ".log")).open("wb") as log:
            code = subprocess.run(["/usr/bin/time", "-v", "timeout", "--kill-after=30", str(seconds),
                                   "lake", "build", mod], cwd=formal, env=clean_env, stdout=log,
                                  stderr=subprocess.STDOUT).returncode
        write_json(label + ".json", {"module": mod, "started": moment, "finished": resources(),
                   "elapsed_seconds": round(time.monotonic()-started, 3), "exit_code": code})
        require(code == 0, "Genuine Lake prerequisite build failed at " + label)
    complete = sources_and_builds(True)
    write_json("runtime-prebuilt.json", {"pins": runtime(), "reductions": complete,
               "lakefile_sha256": file_hash(formal / "lakefile.toml"), "resources": resources()})


def read_audit(raw, trace, code):
    require(raw.get("file") == PROOF and raw.get("theorem") == "OMA.solution" and raw.get("target") == EXPECTED
            and raw.get("type") == "step" and raw.get("imports") == MODULES[-1], "Raw verdict names a different target")
    guard = "example : _root_." + EXPECTED + " := _root_.OMA.solution"
    reached = ("+ GUARD='" + guard + "'") in trace
    invoked = "timeout 1800 lake env lean --json " in trace
    codes = re.findall(r"^\+ RC=(-?\d+)$", trace, re.M)
    compiler_exit = int(codes[-1]) if codes else None
    accepted = raw.get("verdict") == "accepted"
    axioms = None
    verified = False
    if accepted:
        require(code == 0 and compiler_exit == 0 and reached and invoked and
                ("timeout 1200 lake build " + MODULES[-1]) in trace, "Missing exact stock guard or compiler run")
        markers = re.findall(r"^\+ NONCE=(OMA_AUDIT_[0-9a-f]{32})$", trace, re.M)
        require(len(markers) == 1, "Missing unique stock audit marker")
        lines = raw["log"].splitlines()
        require(lines.count(markers[0]) == 1, "Stock audit marker differs from the terminal verdict")
        reports = []
        for line in lines[lines.index(markers[0])+1:]:
            match = re.fullmatch(r"'OMA\.solution' depends on axioms: \[([^\]]*)\]", line)
            if match:
                reports.append([a.strip() for a in match[1].split(",") if a.strip()])
            elif line == "'OMA.solution' does not depend on any axioms":
                reports.append([])
        require(len(reports) == 1 and set(reports[0]) <= ALLOW, "Missing or invalid authenticated axiom report")
        axioms, verified = reports[0], True
    else:
        require(raw.get("verdict") in {"fault", "rejected"} and code != 0, "Inconsistent stock failure result")
    return {"actual_axioms": axioms, "nonce_authenticated": verified, "qualified_guard": guard,
            "guard_reached": reached, "candidate_compiler_started": invoked, "candidate_compiler_exit_code": compiler_exit}


def check(req, manifest):
    options = subprocess.check_output(["findmnt", "-n", "-o", "OPTIONS", "--target", str(checkout)], text=True).strip()
    require("ro" in options.split(","), "Checker source and Git metadata must be mounted read-only")
    write_json("source-mount.json", {"at": utc(), "options": options})
    pin = runtime()
    prebuilt = json.loads((results / "runtime-prebuilt.json").read_bytes())
    require(prebuilt["pins"] == pin and prebuilt["reductions"] == sources_and_builds(True)
            and prebuilt["lakefile_sha256"] == file_hash(formal / "lakefile.toml"), "Prebuild evidence changed")
    before = snapshot(req, manifest)
    write_json("inputs-before.json", before)
    env = dict(clean_env, OMA_FC=str(formal))
    start = utc()
    start_monotonic = time.monotonic()
    with (results / "bash-trace.log").open("wb") as trace, (results / "output.log").open("wb") as log:
        env["BASH_XTRACEFD"] = str(trace.fileno())
        code = subprocess.run(["/usr/bin/time", "-v", "-o", str(results / "time.txt"), "bash", "-x", "tools/check.sh",
                               PROOF, str(results / "verdict.json")], cwd=checkout, env=env, pass_fds=(trace.fileno(),),
                              stdout=log, stderr=subprocess.STDOUT).returncode
    duration = round(time.monotonic()-start_monotonic, 3)
    raw_path = results / "verdict.json"
    write_json("stock-process.json", {"started_at": start, "finished_at": utc(), "elapsed_seconds": duration,
               "stock_exit_code": code, "verdict_sha256": file_hash(raw_path) if raw_path.is_file() else None,
               "resources": resources()})
    after = snapshot(req, manifest)
    write_json("inputs-after.json", after)
    postbuild = sources_and_builds(True)
    require(before == after and runtime() == pin, "Canonical inputs or pinned runtime changed during stock check")
    lakefile_hash = file_hash(formal / "lakefile.toml")
    write_json("runtime-postcheck.json", {"pins": pin, "reductions": postbuild,
               "lakefile_sha256": lakefile_hash, "resources": resources(),
               "trace_changes": [name for name, row in postbuild.items()
                                 if row["trace_sha256"] != prebuilt["reductions"][name]["trace_sha256"]]})
    require(lakefile_hash == prebuilt["lakefile_sha256"], "Formal Conjectures checker configuration changed")
    require(all(row["olean_sha256"] == prebuilt["reductions"][name]["olean_sha256"]
                for name, row in postbuild.items()), "Genuine prebuilt reduction object changed during check")
    raw = json.loads((results / "verdict.json").read_bytes())
    audited = read_audit(raw, (results / "bash-trace.log").read_text(errors="replace"), code)
    hashes = {p.name: file_hash(p) for p in results.iterdir() if p.is_file() and p.name != "stock-wrapper.log"}
    head = req["head_sha"]
    write_json("terminal-review.json", {"started_at": start, "finished_at": utc(), "elapsed_seconds": duration,
               "raw_verdict": raw["verdict"], "reason": raw.get("reason"), "exit_code": code, "wrapper_exit_code": code,
               "source_author": "parker-spec", "source_PR": 108944, "source_path": PROOF, "proof_bytes": 8318,
               "proof_sha256_before": SOURCE, "proof_sha256_after": SOURCE, "checker_sha256": CHECKER,
               "executed_git_head_before": head, "executed_git_head_after": head, "execution_tree_sha": req["tree_sha"],
               "execution_parents": [req["parent_sha"]], "inputs_before_sha256": hashes["inputs-before.json"],
               "inputs_after_sha256": hashes["inputs-after.json"], "checked_input_count": len(after["files"]),
               "target": EXPECTED, "theorem": "OMA.solution", "files_sha256": hashes, "event_sha": event_sha,
               "actions_run_id": os.environ.get("GITHUB_RUN_ID"), "actions_run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
               **audited})
    return code


def main():
    args = argparse.ArgumentParser()
    args.add_argument("phase", choices=["restore", "cache", "prebuild", "check"])
    phase = args.parse_args().phase
    require(os.environ.get("GITHUB_REPOSITORY") == "tharunekam/math-work" and
            os.environ.get("GITHUB_REF") == "refs/heads/research/math-fleet/w04" and
            os.environ.get("GITHUB_EVENT_NAME") == "push", "Wrong repository/ref/event")
    require(re.fullmatch("[0-9a-f]{40}", event_sha) and PACKET == workspace / "evidence" / LANE,
            "Unexpected event SHA or packet location")
    require(text(workspace / "evidence", "rev-parse", "HEAD") == event_sha, "Evidence checkout differs from event")
    req, manifest, raw, proof = read_packet()
    if phase == "restore":
        restore(req, manifest, raw, proof)
    elif phase == "cache":
        fill_cache()
    elif phase == "prebuild":
        prebuild(req, manifest)
    else:
        return check(req, manifest)
    return 0


if __name__ == "__main__":
    workspace = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
    work = Path(os.environ["RUNNER_TEMP"]).resolve() / "w04-erdos-check"
    checkout, formal, results = work / "candidate", workspace / "formal", work / "results"
    event_sha = os.environ.get("GITHUB_SHA", "")
    clean_env = {k: os.environ[k] for k in ("HOME", "PATH", "LANG", "LC_ALL", "XDG_CACHE_HOME") if k in os.environ}
    clean_env.update(GIT_TERMINAL_PROMPT="0", GIT_NO_REPLACE_OBJECTS="1", GIT_OPTIONAL_LOCKS="0",
                     PYTHONDONTWRITEBYTECODE="1")
    try:
        exit_code = main()
    except (OSError, ValueError, RuntimeError, KeyError, subprocess.CalledProcessError) as exc:
        if results.is_dir():
            write_json("runner-fault-" + sys.argv[1] + ".json", {"at": utc(), "phase": sys.argv[1],
                       "observed_error": str(exc), "event_sha": event_sha, "resources": resources()})
        raise
    sys.exit(exit_code)
