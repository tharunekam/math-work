"""Pinned, unmodified upstream stock verification for sess-20261210-0027-b95b.

Recovered after executor loss. This driver records evidence; only the upstream
checker can accept the proof. Candidate, driver and pins share the event commit.
"""
import datetime
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time
import traceback

HERE = Path(__file__).resolve().parent
HARNESS = HERE.parents[3]
ROOT = HARNESS.parent
CHECKER, FORMAL, RESULT = ROOT / "canonical", ROOT / "formal", ROOT / "results"
PINS = json.loads((HERE / "pins.json").read_bytes())
LEAF = "Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2"
PROOF = "proofs/" + LEAF + ".lean"
MODULE = "OMAReductions.R_" + LEAF.rsplit(".", 1)[0].replace(".", "_")
TARGET = "OMA." + MODULE.split(".", 1)[1] + ".H2"
PREREQUISITE = "reductions/" + LEAF.rsplit(".", 1)[0] + ".lean"
POLICY = {"build_seconds": 1200, "submission_seconds": 1800,
          "memory_policy": "official check-proof.yml single Ubuntu hosted runner; no added cap"}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def save(name, value):
    RESULT.mkdir(parents=True, exist_ok=True)
    (RESULT / name).write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()


def fingerprint(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "blob": hashlib.sha1(b"blob " + str(len(data)).encode() + bytes([0]) + data).hexdigest()}


def at_head(repo, path):
    result = fingerprint((repo / path).read_bytes())
    require(result["blob"] == git(repo, "rev-parse", "HEAD:" + path),
            "working copy differs from HEAD: " + path)
    return result


def source_fingerprint():
    return {key: PINS["source"][key] for key in ("bytes", "sha256", "blob")}


def validate():
    require(PINS["session"] == "sess-20261210-0027-b95b", "wrong session")
    require(PINS["ready"] is True, "not armed: select the final candidate and rebind pins.json")
    path = PINS["source"]["path"]
    require(path.startswith("verification/e107-reduced-9538/session-b95b/") and
            ".." not in Path(path).parts, "candidate outside delegated scope")
    require(PINS["source"]["bytes"] <= 524288, "candidate exceeds stock lint byte limit")
    require(PINS["proof"] == PROOF and PINS["target"] == TARGET, "wrong registered target")
    require(PINS["limits"] == POLICY, "stock resource policy changed")


def preflight():
    validate()
    event = os.environ["DRIVER_COMMIT"]
    require(git(HARNESS, "rev-parse", "HEAD") == event, "wrong event/source/driver revision")
    require(at_head(HARNESS, PINS["source"]["path"]) == source_fingerprint(), "candidate hash mismatch")
    for name in ("verify.py", "pins.json"):
        at_head(HARNESS, str((HERE / name).relative_to(HARNESS)))
    source = (HARNESS / PINS["source"]["path"]).read_bytes()
    require(source.splitlines()[0] == ("import " + MODULE).encode(), "wrong registered import")
    if os.environ.get("GITHUB_OUTPUT"):
        with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as out:
            out.write("canonical=" + PINS["canonical_commit"] + "\n")
            out.write("formal=" + PINS["formal_commit"] + "\n")
    save("preflight.json", {"session": PINS["session"], "event_commit": event,
                           "source": PINS["source"], "ready": True})
    shutil.copyfile(HERE / "pins.json", RESULT / "pins.json")


def formal_pins():
    require(git(FORMAL, "rev-parse", "HEAD") == PINS["formal_commit"], "wrong Formal Conjectures")
    require((FORMAL / "lean-toolchain").read_text().strip() == PINS["lean_toolchain"],
            "wrong Lean toolchain")
    data = (FORMAL / "lake-manifest.json").read_bytes()
    require(fingerprint(data)["sha256"] == PINS["lake_manifest_sha256"], "Lake manifest changed")
    return json.loads(data)


def bind():
    preflight()
    require(git(CHECKER, "rev-parse", "HEAD") == PINS["canonical_commit"], "wrong canonical revision")
    require(not git(CHECKER, "ls-tree", "HEAD", "--", PROOF), "proof already exists on pinned upstream")
    formal_pins()
    inputs = {}
    for path, blob in PINS["trusted_blobs"].items():
        inputs[path] = at_head(CHECKER, path)
        require(inputs[path]["blob"] == blob, "wrong trusted upstream blob: " + path)
        if path.startswith(("tools/", "reductions/", ".github/")):
            out = RESULT / "trusted-inputs" / path
            out.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(CHECKER / path, out)
    catalog = json.loads((CHECKER / "data/catalog.json").read_bytes())
    require(catalog["meta"]["upstreamCommit"] == PINS["formal_commit"], "catalog dependency mismatch")
    source = (HARNESS / PINS["source"]["path"]).read_bytes()
    (RESULT / "submitted.lean").write_bytes(source)
    (CHECKER / "proofs").mkdir(exist_ok=True)
    (CHECKER / PROOF).write_bytes(source)
    require(not git(CHECKER, "diff", "--name-only", "HEAD", "--", "tools", "data", "reductions", "statements"),
            "trusted checker, catalogue, or ancestor modified")
    save("binding.json", {"session": PINS["session"], "canonical_commit": PINS["canonical_commit"],
         "driver_and_source_commit": os.environ["DRIVER_COMMIT"], "source": PINS["source"],
         "formal_commit": PINS["formal_commit"], "target": TARGET, "inputs": inputs})


def deps():
    manifest = formal_pins()
    packages = {}
    for item in manifest["packages"]:
        revision = git(FORMAL / ".lake/packages" / item["name"], "rev-parse", "HEAD")
        require(revision == item["rev"], "wrong dependency revision: " + item["name"])
        packages[item["name"]] = revision
    require(packages["mathlib"] == PINS["mathlib_commit"], "wrong Mathlib revision")
    save("dependency-pins.json", packages)


def exact_target(value):
    expected = {"ok": True, "errors": [], "imports": MODULE, "target": TARGET,
                "theorem": "OMA.solution", "file": PROOF, "prerequisite": PREREQUISITE,
                "problem": LEAF, "type": "step"}
    return value.get("ok") is True and all(value.get(key) == item for key, item in expected.items())


def unchanged(binding):
    require(git(CHECKER, "rev-parse", "HEAD") == PINS["canonical_commit"] == binding["canonical_commit"],
            "checker revision changed")
    require(git(HARNESS, "rev-parse", "HEAD") == os.environ["DRIVER_COMMIT"] ==
            binding["driver_and_source_commit"], "driver/source revision changed")
    require(at_head(HARNESS, PINS["source"]["path"]) == source_fingerprint(), "source changed")
    require(fingerprint((CHECKER / PROOF).read_bytes()) == source_fingerprint(), "submitted bytes changed")
    require(fingerprint((RESULT / "submitted.lean").read_bytes()) == source_fingerprint(), "artifact source changed")
    for path, row in binding["inputs"].items():
        require(at_head(CHECKER, path) == row, "trusted input changed: " + path)


def check():
    validate()
    require(sys.platform.startswith("linux"), "expected official Ubuntu checker platform")
    binding = json.loads((RESULT / "binding.json").read_bytes())
    unchanged(binding)
    deps()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "OMA_FC_TEMPLATE", "OMA_FC_SHARED_SOURCES"):
        require(not os.environ.get(key), "unexpected environment override: " + key)
    require(os.environ.get("OMA_NO_LOCAL_CHECKS", "0") == "0", "runner forbids Lean checks")
    version = subprocess.check_output(["lean", "--version"], text=True)
    require("4.33.1" in version and PINS["lean_commit"] in version, "wrong Lean binary: " + version)
    binaries = {cmd: shutil.which(cmd) for cmd in ("bash", "python3", "git", "timeout", "lake", "lean")}
    require(all(binaries.values()), "required executable absent")
    save("checker-environment.json", {"version": version.strip(), "platform": sys.platform,
         "executables": binaries, "limits": POLICY, "runner_os": os.environ.get("RUNNER_OS"),
         "runner_image": os.environ.get("ImageOS"), "runner_image_version": os.environ.get("ImageVersion")})
    env = dict(os.environ, OMA_FC=str(FORMAL), OMA_CHECK_GIT_SOURCE="1")
    with (RESULT / "lint.json").open("wb") as out, (RESULT / "lint.stderr").open("wb") as err:
        lint_run = subprocess.run(["python3", "-I", "tools/lint.py", PROOF, "data/catalog.json"],
                                 cwd=CHECKER, env=env, stdin=subprocess.DEVNULL, stdout=out, stderr=err)
    lint = json.loads((RESULT / "lint.json").read_bytes())
    require(lint_run.returncode == 0 and exact_target(lint), "official lint did not accept exact target")
    command = ["bash", "tools/check.sh", PROOF, str(RESULT / "official-verdict.json")]
    started = datetime.datetime.now(datetime.timezone.utc).isoformat()
    tick = time.monotonic()
    with (RESULT / "checker.stdout").open("wb") as out, (RESULT / "checker.stderr").open("wb") as err:
        run = subprocess.run(command, cwd=CHECKER, env=env, stdin=subprocess.DEVNULL, stdout=out, stderr=err)
    elapsed = round(time.monotonic() - tick, 2)
    verdict, path = {}, RESULT / "official-verdict.json"
    if path.is_file() and path.stat().st_size:
        try:
            verdict = json.loads(path.read_bytes())
        except ValueError as exc:
            verdict = {"malformed_verdict": str(exc)}
    unchanged(binding)
    passed = run.returncode == 0 and exact_target(verdict) and verdict.get("verdict") == "accepted"
    receipt = {"session": PINS["session"], "status": "ACCEPTED" if passed else "NOT_ACCEPTED",
               "passed": passed, "start_utc": started, "duration_seconds": elapsed,
               "command": command, "cwd": str(CHECKER), "exit_code": run.returncode,
               "canonical_commit": PINS["canonical_commit"], "driver_and_source_commit": os.environ["DRIVER_COMMIT"],
               "source": PINS["source"], "formal_commit": PINS["formal_commit"],
               "lean_commit": PINS["lean_commit"], "mathlib_commit": PINS["mathlib_commit"],
               "target": TARGET, "limits": POLICY, "trusted_inputs_unchanged": True, "verdict": verdict,
               "run_url": os.environ.get("GITHUB_SERVER_URL", "https://github.com") + "/" +
               os.environ.get("GITHUB_REPOSITORY", "tharunekam/math-work") + "/actions/runs/" +
               os.environ.get("GITHUB_RUN_ID", "unknown")}
    save("receipt.json", receipt)
    print(json.dumps({key: receipt[key] for key in ("passed", "status", "duration_seconds", "exit_code", "target")}),
          flush=True)
    require(passed, "unmodified stock checker did not accept this exact candidate")


def finalize():
    if not (RESULT / "receipt.json").exists():
        save("receipt.json", {"session": PINS["session"], "status": "INCOMPLETE", "passed": False,
             "canonical_commit": PINS["canonical_commit"], "source": PINS["source"],
             "driver_and_source_commit": os.environ.get("DRIVER_COMMIT"),
             "reason": "No completed stock result; inspect setup/error logs. This is not acceptance."})
    files = {str(path.relative_to(RESULT)): fingerprint(path.read_bytes())
             for path in sorted(RESULT.rglob("*")) if path.is_file() and path.name != "artifact-manifest.json"}
    save("artifact-manifest.json", files)


if __name__ == "__main__":
    RESULT.mkdir(parents=True, exist_ok=True)
    mode = sys.argv[1]
    try:
        {"preflight": preflight, "bind": bind, "deps": deps, "check": check, "finalize": finalize}[mode]()
    except Exception:
        message = traceback.format_exc()
        (RESULT / (mode + "-error.txt")).write_text(message, encoding="utf-8")
        print(message, file=sys.stderr)
        sys.exit(1)
