#!/usr/bin/env python3
"""sess-20261210-010820-87e9: source-bound prerequisite build and stock replay."""
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import signal
import subprocess
import sys
import time
import traceback

HERE = Path(__file__).resolve().parent
SPEC = json.loads((HERE / "manifest.json").read_text(encoding="utf-8"))
WORK = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
UPSTREAM = WORK / "upstream"
CANDIDATE = WORK / "candidate"
FORMAL = WORK / "formal"
OUT = WORK / "replay-results"
OUT.mkdir(parents=True, exist_ok=True)
ENV = os.environ.copy()
for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
    ENV.pop(key, None)
RECEIPT = {
    "schema": 1,
    "session_id": SPEC["session_id"],
    "success": False,
    "stock_checker_accepted": False,
    "official_upstream_run": False,
    "canonical_acceptance": False,
    "upstream_pull_request": SPEC["upstream_pull_request"],
    "workflow_run": (
        os.environ.get("GITHUB_SERVER_URL", "https://github.com") + "/"
        + os.environ["GITHUB_REPOSITORY"] + "/actions/runs/"
        + os.environ["GITHUB_RUN_ID"]
    ),
    "workflow_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
    "harness_commit": os.environ["GITHUB_SHA"],
    "manifest": SPEC,
    "commands": [],
    "inputs": [],
}
STARTED = time.time()


def sha256(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def write_json(name, data):
    (OUT / name).write_text(json.dumps(data, indent=2, sort_keys=True) + "\n",
                            encoding="utf-8")


def require(condition, reason):
    if not condition:
        raise RuntimeError(reason)


def run(tag, argv, cwd, seconds, *, check=True, tracing=False, extra_env=None):
    """Keep exact commands, all output, elapsed time, exit status and timeouts."""
    stdout = OUT / (tag + ".stdout.log")
    stderr = OUT / (tag + ".stderr.log")
    command = {
        "tag": tag, "argv": [str(x) for x in argv], "cwd": str(cwd),
        "timeout_seconds": seconds, "started_utc": time.strftime(
            "%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "stdout": stdout.name, "stderr": stderr.name,
    }
    RECEIPT["commands"].append(command)
    write_json("progress.json", RECEIPT)
    print("START " + tag, flush=True)
    begin = time.monotonic()
    env = ENV.copy()
    env.update(extra_env or {})
    trace = None
    pass_fds = ()
    try:
        if tracing:
            trace_path = OUT / (tag + ".xtrace.log")
            trace = trace_path.open("wb")
            env["BASH_XTRACEFD"] = str(trace.fileno())
            pass_fds = (trace.fileno(),)
            command["xtrace"] = trace_path.name
        with stdout.open("wb") as sout, stderr.open("wb") as serr:
            proc = subprocess.Popen(command["argv"], cwd=cwd, env=env,
                                    stdout=sout, stderr=serr, start_new_session=True,
                                    pass_fds=pass_fds)
            command["timed_out"] = False
            while True:
                remaining = seconds - (time.monotonic() - begin)
                if remaining <= 0:
                    command["timed_out"] = True
                    os.killpg(proc.pid, signal.SIGTERM)
                    try:
                        proc.wait(timeout=20)
                    except subprocess.TimeoutExpired:
                        os.killpg(proc.pid, signal.SIGKILL)
                        proc.wait()
                    break
                try:
                    proc.wait(timeout=min(60, remaining))
                    break
                except subprocess.TimeoutExpired:
                    print("RUNNING " + tag + " elapsed_seconds="
                          + str(round(time.monotonic() - begin)), flush=True)
            command["exit_code"] = proc.returncode
    finally:
        if trace is not None:
            trace.close()
        command["elapsed_seconds"] = round(time.monotonic() - begin, 3)
        for name in ("stdout", "stderr", "xtrace"):
            if name in command and (OUT / command[name]).exists():
                command[name + "_sha256"] = sha256(OUT / command[name])
        write_json("progress.json", RECEIPT)
    print("END " + tag + " exit=" + str(command.get("exit_code"))
          + " seconds=" + str(command["elapsed_seconds"]), flush=True)
    if check:
        require(command.get("exit_code") == 0 and not command.get("timed_out"),
                tag + " failed; see preserved command receipt and logs")
    return command


def text_run(tag, argv, cwd, seconds=60):
    run(tag, argv, cwd, seconds)
    return (OUT / (tag + ".stdout.log")).read_text(encoding="utf-8").strip()


def verify_checkout(label, repo, commit):
    actual = text_run(label + "-head", ["git", "rev-parse", "HEAD"], repo)
    require(actual == commit, label + " checkout commit mismatch")


def bind_files(label, repo, commit, entries):
    paths = [entry["path"] for entry in entries]
    listing = text_run(label + "-tree",
                       ["git", "ls-tree", "-r", commit, "--"] + paths, repo)
    tree = {}
    for line in listing.splitlines():
        head, path = line.split("\t", 1)
        mode, kind, blob = head.split()
        require(kind == "blob" and mode in ("100644", "100755"),
                "unexpected Git entry for " + path)
        tree[path] = blob
    for entry in entries:
        path = entry["path"]
        require(path in tree, "missing pinned Git path " + path)
        data = (repo / path).read_bytes()
        blob = git_blob(data)
        require(blob == tree[path], "working bytes differ from pinned Git tree: " + path)
        if entry.get("blob"):
            require(blob == entry["blob"], "unexpected canonical blob: " + path)
        record = {
            "checkout": label, "commit": commit, "path": path,
            "bytes": len(data), "git_blob": blob,
            "sha256": hashlib.sha256(data).hexdigest(),
        }
        RECEIPT["inputs"].append(record)
        # The catalogue is pinned and hashed; avoid duplicating its large contents.
        if path != "data/catalog.json":
            destination = OUT / "inputs" / label / path
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(data)


def assert_inputs_unchanged():
    roots = {"upstream": UPSTREAM, "candidate": CANDIDATE}
    for item in RECEIPT["inputs"]:
        require(sha256(roots[item["checkout"]] / item["path"]) == item["sha256"],
                "pinned input changed during replay: " + item["path"])
    require(sha256(FORMAL / "lake-manifest.json") == SPEC["formal_manifest_sha256"],
            "Formal Conjectures dependency manifest changed")
    require(sha256(FORMAL / "lakefile.toml") == RECEIPT["prepared_lakefile_sha256"],
            "stock replay changed the historical-library configuration")
    for module in SPEC["source_modules"]:
        staged = FORMAL / (module["module"].replace(".", "/") + ".lean")
        require(staged.read_bytes() == (UPSTREAM / module["path"]).read_bytes(),
                "staged prerequisite bytes changed: " + module["module"])


def main():
    require(platform.machine() == "x86_64", "this release is pinned for x86_64")
    require(ENV.get("OMA_NO_LOCAL_CHECKS", "0") == "0",
            "runner disables Lean execution; do not override it")
    for key in ("OMA_FC_TEMPLATE", "OMA_FC_SHARED_SOURCES", "OMA_CHECK_GIT_SOURCE"):
        require(not ENV.get(key), "unexpected checker environment: " + key)

    shutil.copyfile(HERE / "manifest.json", OUT / "manifest.json")
    shutil.copyfile(HERE / "replay.py", OUT / "replay.py")
    verify_checkout("harness", WORK / "harness", os.environ["GITHUB_SHA"])
    verify_checkout("upstream", UPSTREAM, SPEC["upstream_commit"])
    verify_checkout("candidate", CANDIDATE, SPEC["candidate_commit"])
    verify_checkout("formal", FORMAL, SPEC["formal_conjectures_commit"])
    bind_files("upstream", UPSTREAM, SPEC["upstream_commit"],
               SPEC["checker_files"] + SPEC["source_modules"])
    bind_files("candidate", CANDIDATE, SPEC["candidate_commit"],
               [{"path": SPEC["candidate_path"], "blob": SPEC["candidate_blob"]}])
    require(sha256(CANDIDATE / SPEC["candidate_path"]) == SPEC["candidate_sha256"],
            "candidate SHA-256 differs from the original submitted source")
    present = text_run("candidate-on-upstream",
                       ["git", "ls-tree", SPEC["upstream_commit"], "--",
                        SPEC["candidate_path"]], UPSTREAM)
    require(not present, "candidate already exists on pinned upstream; reconcile its landing")
    catalogue = json.loads((UPSTREAM / "data/catalog.json").read_text(encoding="utf-8"))
    require(catalogue["meta"]["upstreamCommit"] == SPEC["formal_conjectures_commit"],
            "canonical checker catalogue selects another Formal Conjectures commit")
    require((FORMAL / "lean-toolchain").read_text().strip()
            == "leanprover/lean4:v" + SPEC["lean_version"], "Lean toolchain pin mismatch")
    require(sha256(FORMAL / "lake-manifest.json") == SPEC["formal_manifest_sha256"],
            "Formal Conjectures manifest digest mismatch")
    packages = json.loads((FORMAL / "lake-manifest.json").read_text())["packages"]
    require(next(p["rev"] for p in packages if p["name"] == "mathlib")
            == SPEC["mathlib_commit"], "Mathlib manifest pin mismatch")
    shutil.copyfile(FORMAL / "lake-manifest.json", OUT / "lake-manifest.json")
    shutil.copyfile(FORMAL / "lakefile.toml", OUT / "lakefile-original.toml")

    runtime = Path(os.environ["RUNNER_TEMP"]) / "a154258-87e9-runtime"
    runtime.mkdir(parents=True, exist_ok=True)
    archive = runtime / "lean-4.33.1-linux.tar.zst"
    run("download-lean", ["curl", "--fail", "--location", "--silent", "--show-error",
                         "--retry", "3", "--retry-delay", "2", "--max-time", "900",
                         SPEC["lean_archive_url"], "-o", archive], WORK, 1100)
    require(archive.stat().st_size == SPEC["lean_archive_bytes"], "release size mismatch")
    require(sha256(archive) == SPEC["lean_archive_sha256"], "release checksum mismatch")
    run("extract-lean", ["tar", "--zstd", "-xf", archive, "-C", runtime], WORK, 600)
    archive.unlink()
    ENV["PATH"] = str(runtime / "lean-4.33.1-linux/bin") + os.pathsep + ENV["PATH"]
    version = text_run("lean-version", ["lean", "--version"], FORMAL)
    require(("version " + SPEC["lean_version"] + ",") in version
            and SPEC["lean_commit"] in version, "released compiler identity mismatch")
    text_run("lake-version", ["lake", "--version"], FORMAL)
    # Every canonical source and the candidate import Mathlib, so its full closure is required.
    run("mathlib-cache", ["lake", "exe", "cache", "get", "Mathlib"], FORMAL, 3600)
    package_heads = {}
    for index, package in enumerate(packages):
        actual = text_run("package-" + str(index),
                          ["git", "rev-parse", "HEAD"],
                          FORMAL / ".lake/packages" / package["name"])
        require(actual == package["rev"], "dependency revision mismatch: " + package["name"])
        package_heads[package["name"]] = actual
    RECEIPT["package_heads"] = package_heads

    # Exactly the configuration used by stock check.sh for historically accepted libraries.
    lakefile = FORMAL / "lakefile.toml"
    content = lakefile.read_text(encoding="utf-8")
    for library in ("OMAReductions", "OMAStatements"):
        (FORMAL / library).mkdir(exist_ok=True)
        opts = "leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }"
        globs = 'globs = ["%s.+"]' % library
        if 'name = "%s"' % library not in content:
            content += '\n[[lean_lib]]\nname = "%s"\n%s\n%s\n' % (library, globs, opts)
        elif globs + "\n" + opts not in content:
            content = content.replace(globs + "\n", globs + "\n" + opts + "\n", 1)
    lakefile.write_text(content, encoding="utf-8")
    RECEIPT["prepared_lakefile_sha256"] = sha256(lakefile)
    shutil.copyfile(lakefile, OUT / "lakefile-prepared.toml")

    # Use the canonical Lean parser/stager, without edits or custom replacement modules.
    run("stage-prerequisites",
        ["lean", "--run", UPSTREAM / "tools/oma_stage.lean", UPSTREAM,
         SPEC["prerequisite_module"]], FORMAL, 60)
    for module in SPEC["source_modules"]:
        staged = FORMAL / (module["module"].replace(".", "/") + ".lean")
        require(staged.read_bytes() == (UPSTREAM / module["path"]).read_bytes(),
                "canonical staging changed bytes: " + module["module"])
    run("prebuild-prerequisites", ["lake", "build", SPEC["prerequisite_module"]],
        FORMAL, SPEC["prebuild_timeout_seconds"])
    RECEIPT["compiled_prerequisites"] = []
    for module in SPEC["source_modules"]:
        obj = FORMAL / ".lake/build/lib/lean" / (
            module["module"].replace(".", "/") + ".olean")
        require(obj.is_file(), "Lake did not produce required object: " + module["module"])
        RECEIPT["compiled_prerequisites"].append({
            "module": module["module"], "path": str(obj),
            "bytes": obj.stat().st_size, "sha256": sha256(obj),
        })

    # The root statement has its original placeholder. Audit proved reduction mains, not that placeholder.
    probe = FORMAL / "A15425887e9PrerequisiteAudit.lean"
    probe.write_text("import " + SPEC["prerequisite_module"] + "\n"
                     + "".join("#print axioms _root_." + name + "\n"
                               for name in SPEC["prerequisite_theorems"]),
                     encoding="utf-8")
    shutil.copyfile(probe, OUT / probe.name)
    run("prerequisite-axioms", ["lake", "env", "lean", "--json", probe.name], FORMAL, 300)
    messages = [json.loads(line) for line in
                (OUT / "prerequisite-axioms.stdout.log").read_text().splitlines() if line.strip()]
    require(not any(m.get("severity") == "error" for m in messages),
            "prerequisite axiom audit reported an error")
    axiom_reports = {}
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for line_number, name in enumerate(SPEC["prerequisite_theorems"], 2):
        matching = [m for m in messages if m.get("severity") == "information"
                    and Path(m.get("fileName", "")).name == probe.name
                    and m.get("pos", {}).get("line") == line_number
                    and m.get("pos", {}).get("column") == 0
                    and not m.get("caption")]
        require(len(matching) == 1, "missing unique axiom report for " + name)
        report = matching[0]["data"].strip()
        if report == "'" + name + "' does not depend on any axioms":
            axioms = set()
        else:
            match = re.fullmatch(re.escape("'" + name + "'")
                                 + r" depends on axioms: \[([^\]]*)\]", report, re.S)
            require(match is not None, "unrecognized axiom report for " + name)
            axioms = {a.strip() for a in match.group(1).split(",") if a.strip()}
        require(axioms <= allowed, "forbidden prerequisite axioms: " + repr(axioms - allowed))
        axiom_reports[name] = sorted(axioms)
    RECEIPT["prerequisite_axioms"] = axiom_reports
    write_json("prerequisite-axioms.json", axiom_reports)

    destination = UPSTREAM / SPEC["candidate_path"]
    destination.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(CANDIDATE / SPEC["candidate_path"], destination)
    require(sha256(destination) == SPEC["candidate_sha256"], "candidate copy changed")
    # No stock checker options, timeout, source, guard or audit are patched.
    # Bash tracing preserves internal captured compiler messages; it changes no commands.
    stock = run("stock-check",
                ["bash", "-x", "tools/check.sh", SPEC["candidate_path"], OUT / "verdict.json"],
                UPSTREAM, SPEC["stock_timeout_seconds"], check=False, tracing=True,
                extra_env={"OMA_FC": str(FORMAL)})
    require((OUT / "verdict.json").is_file(), "stock checker produced no verdict")
    verdict = json.loads((OUT / "verdict.json").read_text(encoding="utf-8"))
    RECEIPT["stock_verdict"] = verdict
    assert_inputs_unchanged()
    require(sha256(destination) == SPEC["candidate_sha256"],
            "stock checker changed the candidate source")
    require(stock["exit_code"] == 0 and not stock["timed_out"],
            "stock checker failed: " + str(verdict.get("reason")))
    require(verdict.get("verdict") == "accepted"
            and verdict.get("type") == "reduction"
            and verdict.get("theorem") == SPEC["expected_theorem"]
            and verdict.get("target") == SPEC["expected_target"],
            "stock verdict does not accept the exact registered reduction")
    RECEIPT["stock_checker_accepted"] = True
    RECEIPT["success"] = True


try:
    main()
except Exception as exc:
    RECEIPT["error"] = str(exc)
    (OUT / "exception.log").write_text(traceback.format_exc(), encoding="utf-8")
    print("REPLAY FAILED: " + str(exc), flush=True)
finally:
    RECEIPT["elapsed_seconds"] = round(time.time() - STARTED, 3)
    RECEIPT["finished_utc"] = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
    write_json("receipt.json", RECEIPT)
    files = sorted(p for p in OUT.rglob("*") if p.is_file() and p.name != "SHA256SUMS")
    (OUT / "SHA256SUMS").write_text(
        "".join(sha256(p) + "  " + p.relative_to(OUT).as_posix() + "\n" for p in files),
        encoding="utf-8")
    print("Receipt: " + str(OUT / "receipt.json"), flush=True)
sys.exit(0 if RECEIPT["success"] else 1)
