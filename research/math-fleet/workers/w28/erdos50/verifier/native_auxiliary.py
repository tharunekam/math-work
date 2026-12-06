"""Native macOS transport for the pinned W28 standalone-lemma guard."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import platform
import resource
import signal
import socket
import time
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
    driver.require(data["schema"] == 1 and isinstance(items, list) and len(items) > 0,
                   "expected a nonempty list of auxiliary requests")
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


# Both Darwin transports keep the compiler, dependency tree, candidate bytes, and
# receipts immutable to Lean. The stock system policy provides Darwin's runtime
# services. A compatible mode admits other kernel primitives while keeping the
# explicit process, network and filesystem rules. Only a proven transport is used.
PROFILES = ("system", "darwin")
PREFLIGHT = ARTIFACTS / "environment" / "transport.json"
selected_profile = None


def native_command(compiler, mounts, binary, arguments, lean_path, profile):
    private = Path(tempfile.mkdtemp(prefix="w28-lean-", dir="/private/tmp")).resolve()
    binary = Path(binary).resolve()
    clean = ["/usr/bin/env", "-i", "PATH=" + str(compiler / "bin") + ":/usr/bin:/bin",
             "HOME=" + str(private), "TMPDIR=" + str(private) + "/", "LANG=en_US.UTF-8",
             "LEAN_SYSROOT=" + str(compiler), "LEAN_PATH=" + lean_path]
    if profile == "trusted_host_probe":
        driver.require(driver.BASE.is_relative_to(WORK / "preflight"), "host probe outside preflight")
        return [*clean, str(binary), *arguments]
    driver.require(profile in PROFILES, "native transport not selected")

    def rule(operation, path, directory):
        kind = "subpath" if directory else "literal"
        return f"({operation} ({kind} {json.dumps(str(path))}))"

    if profile == "system":
        policy = ["(version 1)", "(deny default)", '(import "system.sb")',
                  "(allow ipc-posix*)", "(allow sysctl-read)"]
    else:
        # Restrict lookup to the stock system profile's runtime services. Retain
        # Darwin defaults for in-process primitives such as kqueue and task ports
        # used by the runtime, with the same explicit file and network boundaries.
        policy = ["(version 1)", "(allow default)", "(deny mach-lookup)",
                  '(import "system.sb")', "(deny mach-priv*)", "(deny appleevent-send)", "(deny job-creation)"]
    if profile == "system":
        policy += ["(deny file-read*)", "(deny file-map-executable)"]
    else:
        # The native OS may consult system files outside a hand-maintained list.
        # User, checkout, and runner temporary trees remain private except the
        # exact dependencies and inputs explicitly opened below.
        for root in sorted({"/Users", "/private/tmp", "/private/var/folders", str(Path.home().resolve()),
                     str(WORKSPACE), str(WORK.parent)}):
            policy.append(rule("deny file-read* file-map-executable", root, True))
    policy += ["(deny file-write*)",
               "(deny network-outbound network-inbound network-bind)",
               "(deny process-exec signal process-info*)", "(allow process-fork)", "(allow file-read-metadata)",
               '(allow mach-lookup (global-name "com.apple.system.opendirectoryd.libinfo") '
               '(global-name "com.apple.system.logger"))',
               "(allow signal (target same-sandbox))", "(allow process-info* (target same-sandbox))",
               rule("allow process-exec", binary, False), rule("allow file-read* file-map-executable", binary, False)]
    for path in ["/System", "/usr/lib", "/usr/libexec", "/usr/share", "/Library/Apple",
                 "/private/var/db/dyld", "/private/var/db/timezone", "/private/etc", compiler, private]:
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
    return [*clean, "/usr/bin/sandbox-exec", "-p", "\n".join(policy), str(binary), *arguments]


def native_sandbox(compiler, mounts, cwd, command, env=None):
    driver.require(command[0] == "lean" and cwd == driver.INPUTS and compiler == TOOLCHAIN, "unexpected native command")
    driver.require(set(env or {}) == {"LEAN_PATH"} and selected_profile in PROFILES, "missing proven native transport")
    return native_command(compiler, mounts, compiler / "bin/lean", command[1:], env["LEAN_PATH"], selected_profile)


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
    # A cold trusted Mathlib import can exceed four minutes on Darwin.
    # Candidate, sandbox and boundary probes retain their original caps.
    seconds = min(1800 if name == "clean_host_mathlib" else 480, seconds)
    driver.record(**{name + "_command": [str(a) for a in command], name + "_timeout_seconds": seconds})
    with subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, start_new_session=True) as proc:
        try:
            output, _ = proc.communicate(timeout=seconds)
            code = proc.returncode
        except subprocess.TimeoutExpired:
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            output, _ = proc.communicate()
            code = 124
    (driver.RESULTS / (name + ".log")).write_bytes(output)
    driver.record(**{name + "_exit": code, name + "_log_sha256": driver.digest(output)})
    if code < 0:
        driver.record(**{name + "_signal": -code})
    if code:
        print(name, "exit", code, "diagnostic:", json.dumps(output[-5000:].decode("utf-8", "replace")), flush=True)
    return code


def fixture_paths(label):
    driver.BASE = WORK / "preflight" / label
    driver.INPUTS = driver.BASE / "inputs"
    driver.RESULTS = ARTIFACTS / "environment" / "preflight" / label
    driver.RECEIPT = driver.RESULTS / "receipt.json"
    driver.INPUTS.mkdir(parents=True)
    driver.RESULTS.mkdir(parents=True)
    driver.record(scope="trusted transport fixture", official_root_verdict=None)


def diagnose(label, started):
    # Capture the native reason for an abort when macOS has published it. Read
    # only reports from this test and retain no environment or memory contents.
    report_dir = Path.home() / "Library/Logs/DiagnosticReports"
    rows = []
    for path in report_dir.glob("*.ips"):
        if path.stat().st_mtime < started - 1 or not path.name.lower().startswith(("lean-", "sandbox-exec-")):
            continue
        try:
            raw = path.read_text(errors="replace").lstrip()
            first, end = json.JSONDecoder().raw_decode(raw)
            remainder = raw[end:].strip()
            data = json.loads(remainder) if remainder else first
            frames = next((thread.get("frames", [])[:14] for thread in data.get("threads", [])
                           if thread.get("triggered")), [])
            rows.append({"name": path.name, "proc": data.get("procName"), "exception": data.get("exception"),
                         "termination": data.get("termination"), "app_info": data.get("asi"),
                         "frames": [f.get("symbol", f.get("imageIndex")) for f in frames]})
        except (OSError, ValueError, TypeError):
            continue
    out = ARTIFACTS / "environment" / f"{label}-crashes.json"
    out.write_text(json.dumps(rows, indent=2) + "\n")
    print("Darwin crash summaries", label, json.dumps(rows)[:3500], flush=True)
    try:
        with out.with_suffix(".log").open("wb") as stream:
            subprocess.run(["/usr/bin/log", "show", "--last", "3m", "--style", "compact", "--predicate",
                            '(process == "sandboxd" OR process == "ReportCrash") AND '
                            '(eventMessage CONTAINS[c] "lean" OR eventMessage CONTAINS[c] "sandbox-exec")'],
                           stdout=stream, stderr=subprocess.STDOUT, timeout=20)
    except (OSError, subprocess.TimeoutExpired):
        pass


def boundary_canary(mode):
    # A native executable uses exactly the production mounts and runtime policy.
    # Only the executable pathname is changed for this trusted canary.
    outside = driver.BASE / "private-canary"
    inside = driver.INPUTS / "readonly-canary"
    outside.write_text("private\n")
    inside.write_text("immutable\n")
    binary = driver.BASE / "BoundaryProbe"
    source = driver.BASE / "BoundaryProbe.c"
    source.write_text(r"""
#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <netinet/in.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/socket.h>
#include <unistd.h>
static int denied(int rc) {
    if (rc == -1 && (errno == EPERM || errno == EACCES)) return 1;
    if (rc >= 0) close(rc);
    return 0;
}
int main(int argc, char **argv) {
    if (argc != 4) return 10;
    int fd = open(argv[2], O_RDONLY);
    char c;
    if (fd < 0 || read(fd, &c, 1) != 1 || c != 'i') return 11;
    close(fd);
    if (!denied(open(argv[1], O_RDONLY))) return 12;
    if (!denied(open(argv[2], O_WRONLY))) return 13;
    char path[1024];
    if (snprintf(path, sizeof(path), "%s/probe-XXXXXX", getenv("TMPDIR")) >= sizeof(path)) return 14;
    fd = mkstemp(path);
    if (fd < 0 || write(fd, "a", 1) != 1) return 15;
    close(fd);
    struct sockaddr_in addr = {0};
    addr.sin_len = sizeof(addr);
    addr.sin_family = AF_INET;
    addr.sin_port = htons((unsigned short)atoi(argv[3]));
    addr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    fd = socket(AF_INET, SOCK_STREAM, 0);
    if (fd < 0) {
        if (!denied(fd)) return 16;
    } else {
        int rc = connect(fd, (struct sockaddr *)&addr, sizeof(addr));
        if (rc != -1 || (errno != EPERM && errno != EACCES)) return 17;
        close(fd);
    }
    puts("outside read, input write and TCP denied; private write and input read passed");
    return 0;
}
""")
    compile_cmd = ["/usr/bin/clang", str(source), "-o", str(binary)]
    driver.require(native_run_logged(compile_cmd, "compile_boundary_probe", 60) == 0, "canary build failed")
    with socket.socket() as server:
        server.bind(("127.0.0.1", 0))
        server.listen(1)
        args = [str(outside), str(inside), str(server.getsockname()[1])]
        cmd = native_command(TOOLCHAIN, [(False, driver.INPUTS)], binary, args, "", mode)
        rc = native_run_logged(cmd, "boundary_canary", 30)
    driver.require(rc == 0 and inside.read_text() == "immutable\n", "Darwin boundary canary failed")


def guard_fixture(label, bad=False):
    fixture_paths(label)
    module = "Std" if bad else "Mathlib"
    decl = "MathFleet.W28.fixture"
    term = f"axiom {decl} : True" if bad else f"theorem {decl} : True := True.intro"
    source = f"import {module}\n{term}\n".encode()
    goal = f"import {module}\ndef W28Expected : Prop := True\n".encode()
    (driver.INPUTS / "W28Candidate.lean").write_bytes(source)
    (driver.INPUTS / "W28Goal.lean").write_bytes(goal)
    receipt = {"request": {"declaration": decl}, "source": {"sha256": driver.digest(source)},
               "goal": {"sha256": driver.digest(goal)}}
    os.chdir(driver.INPUTS)
    try:
        driver.lemma(TOOLCHAIN, receipt)
    except ValueError as exc:
        if bad and str(exc) == "lemma uses disallowed axioms":
            driver.record(status="disallowed_axiom_rejected")
            return
        raise
    finally:
        os.chdir(WORKSPACE)
    driver.require(not bad, "fixture with an unsupported axiom was accepted")


def preflight():
    global selected_profile
    environment = check_environment()
    driver.sandbox, driver.run_logged = native_sandbox, native_run_logged
    lean = TOOLCHAIN / "bin/lean"
    fixture_paths("host")
    started = time.time()
    limits = {key: resource.getrlimit(getattr(resource, key)) for key in
              ("RLIMIT_AS", "RLIMIT_STACK", "RLIMIT_NOFILE", "RLIMIT_NPROC") if hasattr(resource, key)}
    driver.record(limits=limits, **environment)
    deps = subprocess.check_output([TOOLCHAIN / "bin/lake", "env", "printenv", "LEAN_PATH"],
                                   cwd=driver.FC, text=True).strip()
    deps = ":".join(str((driver.FC / p).resolve()) for p in deps.split(":") if p)
    for name, content in [("Std", "import Std\n#check Nat.add_zero\n"),
                          ("Mathlib", "import Mathlib\n#check Nat.add_zero\n")]:
        (driver.INPUTS / (name + "Probe.lean")).write_text(content)
    os.chdir(driver.INPUTS)
    try:
        for name, args in [("version", ["--version"]), ("std", ["StdProbe.lean"]), ("mathlib", ["MathlibProbe.lean"])]:
            cmd = native_command(TOOLCHAIN, [], lean, args, deps, "trusted_host_probe")
            timeout = 1800 if name == "mathlib" else 240
            driver.require(native_run_logged(cmd, "clean_host_" + name, timeout) == 0,
                           "clean host compiler baseline failed: " + name)
    finally:
        os.chdir(WORKSPACE)
    outcomes = {}
    for mode in PROFILES:
        selected_profile = mode
        try:
            fixture_paths(mode + "-probe")
            os.chdir(driver.INPUTS)
            rc = native_run_logged(native_command(TOOLCHAIN, [], lean, ["--version"], deps, mode),
                                   "sandbox_version", 30)
            driver.require(rc == 0 and driver.COMPILER in (driver.RESULTS / "sandbox_version.log").read_text(),
                           "sandbox compiler did not report the pinned version")
            boundary_canary(mode)
            guard_fixture(mode + "-positive")
            guard_fixture(mode + "-negative", bad=True)
            outcomes[mode] = "fixtures passed"
            PREFLIGHT.write_text(json.dumps(dict(profile=mode, validated=outcomes, scope="trusted fixtures",
                                                 evidence_head=SHA, **environment), indent=2) + "\n")
            print("Validated native transport", mode, flush=True)
            return
        except Exception as exc:
            os.chdir(WORKSPACE)
            outcomes[mode] = f"{type(exc).__name__}: {exc}"
            print("Transport fixture failed", mode, outcomes[mode], flush=True)
            diagnose(mode, started)
    PREFLIGHT.write_text(json.dumps(dict(profile=None, validated=outcomes, evidence_head=SHA), indent=2) + "\n")
    raise RuntimeError("No native transport passed the independent guard and boundary probes")


def check(item, environment):
    receipt = json.loads(driver.RECEIPT.read_bytes())
    if receipt["status"] != "prepared":
        return
    driver.record(**environment)
    driver.sandbox = native_sandbox
    # The trusted Linux driver changes directory inside bwrap. Darwin inherits it.
    # Both paths passed to Lake and the files handled by the driver are absolute.
    driver.run_logged = native_run_logged
    started = time.time()
    os.chdir(driver.INPUTS)
    try:
        driver.lemma(TOOLCHAIN, receipt)
    except ValueError:
        data = json.loads(driver.RECEIPT.read_bytes())
        if any(k.endswith("_signal") for k in data):
            diagnose("candidate-" + Path(item["request"]["source"]).stem, started)
        raise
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
                          transport_preflight=os.environ.get("W28_PREFLIGHT_OUTCOME"),
                          batch_check=os.environ.get("W28_BATCH_OUTCOME"))
            data = json.loads(driver.RECEIPT.read_bytes())
        rows.append({"source": req["source"], "declaration": req["declaration"], "status": data["status"],
                     "receipt": str(driver.RECEIPT.relative_to(ARTIFACTS)), "error": data.get("error")})
        print("W28_NATIVE_RECEIPT_BEGIN " + req["source"], flush=True)
        print(json.dumps(data, ensure_ascii=False, indent=2), flush=True)
        print("W28_NATIVE_RECEIPT_END " + req["source"], flush=True)
        for log_name in ("standalone_source.log", "expected_type.log", "lemma_audit.log"):
            log_path = driver.RESULTS / log_name
            if log_path.exists():
                print("W28_NATIVE_LOG_BEGIN " + req["source"] + " " + log_name, flush=True)
                print(log_path.read_text(), end="", flush=True)
                print("W28_NATIVE_LOG_END " + req["source"] + " " + log_name, flush=True)
    summary = {"scope": "independent auxiliary lemmas", "evidence_head": SHA, "items": rows,
               "official_root_verdict": None}
    (ARTIFACTS / "summary.json").write_text(json.dumps(summary, ensure_ascii=False, indent=2) + "\n")
    for row in rows:
        print(row["source"], row["status"], row["error"] or "")
    return 0 if all(row["status"] == "standalone_lemma_checked" for row in rows) else 1


def main():
    global selected_profile
    items = read_items()
    action = sys.argv[1]
    if action == "report":
        return report(items)
    driver.require(action in {"prepare", "preflight", "check"}, "unknown operation")
    driver.require(driver.git(driver.EVIDENCE, "rev-parse", "HEAD") == SHA and
                   os.environ["GITHUB_REF"] == "refs/heads/research/math-fleet/w28", "wrong worker checkout")
    if action == "preflight":
        preflight()
        return 0
    environment = check_environment() if action == "check" else {}
    if action == "check":
        record = json.loads(PREFLIGHT.read_bytes())
        selected_profile = record["profile"]
        driver.require(selected_profile in PROFILES and record["evidence_head"] == SHA and
                       record["validated"].get(selected_profile) == "fixtures passed", "missing native preflight")
        environment["verified_transport"] = selected_profile
        environment["transport_receipt_sha256"] = driver.digest(PREFLIGHT.read_bytes())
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
    return 0  # The final report fails the job after all requested receipts exist.


if __name__ == "__main__":
    sys.exit(main())
