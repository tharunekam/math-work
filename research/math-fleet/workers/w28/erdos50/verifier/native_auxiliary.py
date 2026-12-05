"""Native macOS transport for the pinned W28 standalone-lemma guard."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile

WORKSPACE = Path.cwd().resolve()
HERE = Path(__file__).resolve().parent
MANIFEST = HERE / "native-auxiliary-manifest.json"
GUARD = HERE / "verify.py"
EXPECTED_GUARD = "6360c9506724afe873fe8221d47a7043f555e66216a7d8112d8fa3fdf7788077"
ARCHIVE = "88c45aad985b5d2a8d925fe10bd1296bd35f66f408480ab182d3facccd065a9d"
ARTIFACTS = WORKSPACE / "native-results"
WORK = Path(os.environ["RUNNER_TEMP"]).resolve() / "w28-native-auxiliary"
TOOLCHAIN = WORK.parent / "lean-4.33.1-darwin_aarch64"
SHA = os.environ["GITHUB_SHA"]

if hashlib.sha256(GUARD.read_bytes()).hexdigest() != EXPECTED_GUARD:
    raise SystemExit("Pinned standalone Lean guard changed")
spec = importlib.util.spec_from_file_location("w28_verify", GUARD)
driver = importlib.util.module_from_spec(spec)
spec.loader.exec_module(driver)


def read_items():
    data = json.loads(MANIFEST.read_bytes())
    items = data["items"]
    driver.require(data["schema"] == 1 and len(items) == 7, "expected seven fixed auxiliary requests")
    names = []
    for item in items:
        request = item["request"]
        driver.valid_request(request)
        driver.require(request["mode"] == "lemma" and "/" not in request["source"], "invalid native request")
        names.append(request["source"])
    driver.require(len(set(names)) == len(items), "duplicate auxiliary file")
    return items


def select_item(item):
    name = Path(item["request"]["source"]).stem
    driver.BASE = WORK / name
    driver.INPUTS = driver.BASE / "inputs"
    driver.RESULTS = ARTIFACTS / name
    driver.RECEIPT = driver.RESULTS / "receipt.json"
    driver.RESULTS.mkdir(parents=True, exist_ok=True)


def prepare(item):
    request = item["request"]
    # Preserve the exact original request bytes, including indentation, order and LF.
    raw_request = (json.dumps(request, indent=2, ensure_ascii=False) + "\n").encode()
    oid = hashlib.sha1(b"blob " + str(len(raw_request)).encode() + b"\0" + raw_request).hexdigest()
    driver.require(oid == item["request_blob"] and driver.digest(raw_request) == item["request_sha256"],
                   "manifest differs from the immutable historical request")
    source, source_info = driver.candidate(request["source"], request["sha256"], SHA)
    goal, goal_info = driver.candidate(request["goal"], request["goal_sha256"], SHA)
    driver.require((source_info["blob"], goal_info["blob"]) == (item["source_blob"], item["goal_blob"]),
                   "historical source or independent goal differs from the triggering Git tree")
    driver.INPUTS.mkdir(parents=True)
    (driver.INPUTS / "W28Candidate.lean").write_bytes(source)
    (driver.INPUTS / "W28Goal.lean").write_bytes(goal)
    driver.record(status="prepared", started=driver.now(), mode="lemma", request=request,
                  request_head=item["request_head"], request_path=item["request_path"],
                  request_blob=oid, request_sha256=item["request_sha256"], linux_run_id=item["linux_run_id"],
                  evidence_head=SHA, run_id=os.environ["GITHUB_RUN_ID"], run_attempt=os.environ["GITHUB_RUN_ATTEMPT"],
                  source=source_info, goal=goal_info, guard_sha256=EXPECTED_GUARD,
                  native_driver_sha256=driver.digest(Path(__file__).read_bytes()),
                  native_manifest_sha256=driver.digest(MANIFEST.read_bytes()), platform=platform.platform(),
                  architecture=platform.machine(), formal=driver.FORMAL, mathlib=driver.MATHLIB,
                  compiler=driver.COMPILER, compiler_archive_sha256=ARCHIVE, official_root_verdict=None)


def native_sandbox(compiler, mounts, cwd, command, env=None):
    driver.require(command[0] == "lean" and cwd == driver.INPUTS and compiler == TOOLCHAIN, "unexpected native command")
    driver.require(set(env or {}) == {"LEAN_PATH"}, "unexpected Lean environment")
    lean = (compiler / "bin/lean").resolve()
    private = Path(tempfile.mkdtemp(prefix="lean-", dir=driver.BASE)).resolve()
    # Every invocation has an empty private HOME/TMPDIR. Only the independent goal
    # compilation receives its own external writable output directory.
    def rule(operation, path, directory):
        kind = "subpath" if directory else "literal"
        return f"({operation} ({kind} {json.dumps(str(path))}))"

    policy = ["(version 1)", "(deny default)", "(allow file-read-metadata)", "(allow sysctl-read)",
              "(allow signal (target same-sandbox))", "(allow process-info* (target same-sandbox))",
              rule("allow process-exec", lean, False)]
    for path in ["/System", "/usr/lib", "/usr/share", "/Library/Apple", "/private/etc", compiler, private]:
        policy.append(rule("allow file-read* file-map-executable", path, True))
    for path in ["/dev/null", "/dev/urandom", "/dev/random", "/dev/zero"]:
        policy.append(rule("allow file-read*", path, False))
    policy += [rule("allow file-write*", private, True), rule("allow file-write-data", "/dev/null", False)]
    for writable, path in mounts:
        path = Path(path).resolve()
        policy.append(rule("allow file-read* file-map-executable", path, path.is_dir()))
        if writable:
            driver.require(path == driver.BASE / "goal-build", "unexpected writable external path")
            policy.append(rule("allow file-write*", path, True))
    return ["/usr/bin/env", "-i", "PATH=" + str(compiler / "bin") + ":/usr/bin:/bin",
            "HOME=" + str(private), "TMPDIR=" + str(private), "LANG=en_US.UTF-8",
            "LEAN_SYSROOT=" + str(compiler), "LEAN_PATH=" + env["LEAN_PATH"],
            "/usr/bin/sandbox-exec", "-p", "\n".join(policy), str(lean), *command[1:]]


def check_environment():
    driver.require(platform.system() == "Darwin" and platform.machine() == "arm64", "expected native Darwin arm64")
    driver.require(Path("/usr/bin/sandbox-exec").is_file(), "Darwin sandbox missing")
    driver.require(driver.git(driver.FC, "rev-parse", "HEAD") == driver.FORMAL, "formal checkout differs")
    driver.require((driver.FC / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1",
                   "compiler pin differs")
    version = subprocess.check_output([TOOLCHAIN / "bin/lean", "--version"], text=True).strip()
    driver.require(driver.COMPILER in version, "wrong native compiler commit")
    raw = (driver.FC / "lake-manifest.json").read_bytes()
    packages = json.loads(raw)["packages"]
    driver.require([p["rev"] for p in packages if p["name"] == "mathlib"] == [driver.MATHLIB], "wrong Mathlib pin")
    for package in packages:
        actual = driver.git(driver.FC / ".lake/packages" / package["name"], "rev-parse", "HEAD")
        driver.require(actual == package["rev"], "different package revision: " + package["name"])
    return {"lean_version": version, "lake_manifest_sha256": driver.digest(raw)}


def native_run_logged(command, name, seconds):
    # A pipe keeps the receipt log itself outside the Lean process. A timeout still
    # preserves whatever diagnostics were emitted and the other cases continue.
    seconds = min(480, seconds)
    driver.record(**{name + "_command": [str(a) for a in command], name + "_timeout_seconds": seconds})
    try:
        proc = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=seconds)
        output, code = proc.stdout, proc.returncode
    except subprocess.TimeoutExpired as exc:
        output, code = exc.stdout or b"", 124
    (driver.RESULTS / (name + ".log")).write_bytes(output)
    driver.record(**{name + "_exit": code, name + "_log_sha256": driver.digest(output)})
    if code:
        print(name, "exit", code, "diagnostic:", json.dumps(output[-5000:].decode("utf-8", "replace")), flush=True)
    return code


def check(item, environment):
    receipt = json.loads(driver.RECEIPT.read_bytes())
    if receipt["status"] != "prepared":
        return
    driver.record(**environment)
    driver.sandbox = native_sandbox
    # The trusted Linux driver changes directory inside bwrap. Darwin inherits it.
    # Both paths passed to Lake and the files handled by the driver are absolute.
    driver.run_logged = native_run_logged
    os.chdir(driver.INPUTS)
    try:
        driver.lemma(TOOLCHAIN, receipt)
    finally:
        os.chdir(WORKSPACE)


def report(items):
    rows = []
    for item in items:
        select_item(item)
        req = item["request"]
        data = json.loads(driver.RECEIPT.read_bytes()) if driver.RECEIPT.exists() else {}
        if data.get("status") in (None, "prepared"):
            driver.record(status="native_environment_incomplete", official_root_verdict=None,
                          request=req, evidence_head=SHA, finished=driver.now(),
                          environment_restore=os.environ.get("W28_RESTORE_OUTCOME"),
                          batch_check=os.environ.get("W28_BATCH_OUTCOME"))
            data = json.loads(driver.RECEIPT.read_bytes())
        rows.append({"source": req["source"], "declaration": req["declaration"], "status": data["status"],
                     "receipt": str(driver.RECEIPT.relative_to(ARTIFACTS)), "error": data.get("error")})
    summary = {"scope": "seven independent auxiliary lemmas", "evidence_head": SHA, "items": rows,
               "official_root_verdict": None}
    (ARTIFACTS / "summary.json").write_text(json.dumps(summary, ensure_ascii=False, indent=2) + "\n")
    for row in rows:
        print(row["source"], row["status"], row["error"] or "")
    return 0 if all(row["status"] == "standalone_lemma_checked" for row in rows) else 1


def main():
    items = read_items()
    action = sys.argv[1]
    if action == "report":
        return report(items)
    driver.require(action in {"prepare", "check"}, "unknown operation")
    driver.require(driver.git(driver.EVIDENCE, "rev-parse", "HEAD") == SHA and
                   os.environ["GITHUB_REF"] == "refs/heads/research/math-fleet/w28", "wrong worker checkout")
    environment = check_environment() if action == "check" else {}
    for item in items:
        select_item(item)
        try:
            if action == "prepare":
                prepare(item)
            else:
                check(item, environment)
        except Exception as exc:
            driver.record(status="native_lemma_verification_failed", operation=action,
                          request=item["request"], evidence_head=SHA, official_root_verdict=None,
                          error=f"{type(exc).__name__}: {exc}", finished=driver.now())
            print(item["request"]["source"], "failed during", action, flush=True)
    return 0  # The final report fails the job after all seven receipts exist.


if __name__ == "__main__":
    sys.exit(main())
