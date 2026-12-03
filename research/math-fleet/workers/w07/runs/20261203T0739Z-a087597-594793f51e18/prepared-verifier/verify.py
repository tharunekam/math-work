#!/usr/bin/env python3
"""Check one registered proof against a pinned, unmodified upstream checker."""
import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import time


FORMAL_COMMIT = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
EXPECTED_MANIFEST = "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9"
LEAN_RELEASE = "leanprover/lean4:v4.33.1"
LEAN_REV = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
CHECKER_HASHES = {
    "tools/check.sh": "28dd2e8934f27c1029a5b8a24637c8c8082c22171a6688e9ca36c373f9854fcf",
    "tools/lint.py": "177a1cef5ed2f5dee19bd66cac0d1c0d11e73b1f4c05aa939248cfd7462f9d0f",
    "tools/oma_stage.lean": "ccf2bd27bc87570ee91426abbac757757239c7a3087beacadca12d784c4610f4",
    "tools/oma_audit.lean": "d473a98797e10a52126c5960dcdd64c54fe1fb85124b8c4abecb6428d8da820f",
    "tools/proof_checkout.py": "369fd772f51cea7e16f76337da8f37641182d68771ecfa0f3be0841afb855b0f"
}
POLICY_FILES = ['data/catalog.json', 'data/extra.json', 'data/extra2.json', 'data/extra3.json.gz', 'data/placeholders.json', 'tools/large_proofs.txt']
PACKAGES = {
    "mathlib": "0df444a360eaa60ab8c11dca51a86af692955474",
    "plausible": "b7eb3304aeae834b12dda98993a37f6a41f6f0bb",
    "LeanSearchClient": "5f4d51b81cbd3f6b32b156bfad9056621a040404",
    "importGraph": "16f02aa7642864af59f1ff0e384a015994db9118",
    "proofwidgets": "4be2e3d5087eeb272cf5a8853b8f9dd025ef5957",
    "aesop": "3448c0bcc5ce01b2d1546e483ec3620e32df3d0e",
    "Qq": "92c15be17b7caf78c2ad767ec40f89052d908d81",
    "batteries": "4488d40d070b9700d4d5a6aa342f0d40c31b2a2d",
    "Cli": "6130a47896ce867c6a4a55373441e59e565bad0f"
}

def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()


def checked_file(root, relative, expected):
    rel = Path(relative)
    require(not rel.is_absolute() and ".." not in rel.parts, "unsafe path: " + relative)
    path = root / rel
    require(path.is_file() and not path.is_symlink(), "missing regular file: " + str(path))
    require(path.resolve().is_relative_to(root.resolve()), "path escapes root: " + relative)
    data = path.read_bytes()
    require("sha256" in expected or "git_blob" in expected, "missing digest: " + relative)
    if "sha256" in expected:
        require(digest(data) == expected["sha256"], "SHA256 mismatch: " + relative)
    if "bytes" in expected:
        require(len(data) == expected["bytes"], "size mismatch: " + relative)
    if "git_blob" in expected:
        require(git_blob(data) == expected["git_blob"], "Git blob mismatch: " + relative)
    return {"path": relative, "bytes": len(data), "sha256": digest(data), "git_blob": git_blob(data)}


def inspect_lint(value, expected):
    require(value.get("ok") is True and value.get("errors") == [], "official lint did not pass")
    for key in ("file", "type", "problem", "theorem", "target", "imports", "prerequisite"):
        require(value.get(key) == expected[key], "lint identity mismatch: " + key)


def accepted_axioms(verdict, expected, returncode):
    inspect_lint(verdict, expected)
    require(returncode == 0, "official checker exited unsuccessfully")
    require(verdict.get("verdict") == "accepted", "official checker did not accept")
    require(verdict.get("reason") == "kernel accepted; axioms within propext, Classical.choice, Quot.sound",
            "unexpected official acceptance reason")
    log = verdict.get("log", "")
    markers = list(re.finditer(r"(?m)^OMA_AUDIT_[0-9a-f]{32}$", log))
    require(bool(markers), "original verdict lacks the audit marker")
    audit = log[markers[-1].end():].strip()
    name = re.escape("'" + expected["theorem"] + "'")
    reports = re.findall(name + r" (?:does not depend on any axioms|depends on axioms: \[[^\]]*\])", audit)
    require(len(reports) == 1, "original verdict lacks an unambiguous final axiom report")
    if re.fullmatch(name + r" does not depend on any axioms", reports[0]):
        return []
    match = re.fullmatch(name + r" depends on axioms: \[([^\]]*)\]", reports[0], re.S)
    require(match is not None, "original verdict lacks an unambiguous final axiom report")
    axioms = {part.strip() for part in match.group(1).split(",") if part.strip()}
    require(axioms <= ALLOWED_AXIOMS, "forbidden axioms: " + ", ".join(sorted(axioms - ALLOWED_AXIOMS)))
    return sorted(axioms)


def invoke(command, cwd, results, label, env, timeout):
    started = time.monotonic()
    with (results / (label + ".stdout.log")).open("wb") as out, (results / (label + ".stderr.log")).open("wb") as err:
        process = subprocess.Popen(command, cwd=cwd, env=env, stdout=out, stderr=err, start_new_session=True)
        timed_out = False
        try:
            rc = process.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            timed_out = True
            os.killpg(process.pid, signal.SIGKILL)
            process.wait()
            rc = 124
    record = {"argv": command, "cwd": str(cwd), "exit_code": rc,
              "elapsed_seconds": round(time.monotonic() - started, 3), "timed_out": timed_out}
    write_json(results / (label + ".invocation.json"), record)
    return rc


def validate_request(packet):
    request = read_json(packet / "request.json")
    target = request["target_id"]
    require(request["schema_version"] == 1, "unsupported request version")
    require(isinstance(target, str) and re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]{0,210}", target)
            and ".." not in target, "invalid catalog id")
    require(re.fullmatch(r"[0-9a-f]{40}", request["checker_commit"]), "upstream full commit SHA required")
    require(re.fullmatch(r"[0-9a-f]{64}", request["proof_sha256"]), "proof SHA256 required")
    lint = request["expected_lint"]
    require(set(lint) == {"type", "theorem", "imports", "target", "prerequisite", "problem", "file"},
            "expected lint identity is incomplete")
    require(lint["file"] == f"proofs/{target}.lean" and lint["problem"] == target, "submission file identity mismatch")
    require(lint["theorem"] in ("OMA.solution", "OMA.disproof") and isinstance(lint["target"], str)
            and lint["target"] and lint["imports"] and lint["type"] not in ("statement", "reduction"),
            "expected an exact registered proof or disproof")
    sources = request["canonical_inputs"]
    require(isinstance(sources, dict), "canonical_inputs must map canonical paths to SHA256")
    for path, sha in sources.items():
        require(re.fullmatch(r"(?:statements|reductions)/[A-Za-z0-9][A-Za-z0-9_.-]*\.lean", path)
                and ".." not in path and re.fullmatch(r"[0-9a-f]{64}", sha), "invalid canonical source entry")
    if lint["prerequisite"] is not None:
        require(lint["prerequisite"] in sources, "missing required canonical prerequisite")
    proof = checked_file(packet, "candidate.lean", {"sha256": request["proof_sha256"]})
    require(0 < proof["bytes"] <= 524288, "submission exceeds the fleet size limit or is empty")
    return request


def inspect_trusted_sources(checker, request):
    require(git(checker, "rev-parse", "HEAD") == request["checker_commit"], "canonical upstream commit mismatch")
    files = {}
    for name in [*CHECKER_HASHES, *POLICY_FILES, *request["canonical_inputs"]]:
        expected = {"git_blob": git(checker, "rev-parse", "HEAD:" + name)}
        expected_hash = CHECKER_HASHES.get(name) or request["canonical_inputs"].get(name)
        if expected_hash:
            expected["sha256"] = expected_hash
        files[name] = checked_file(checker, name, expected)
    require(read_json(checker / "data/catalog.json")["meta"]["upstreamCommit"] == FORMAL_COMMIT,
            "canonical catalog uses a different Formal Conjectures revision")
    return files


def inspect_runtime(formal, check_packages):
    require(git(formal, "rev-parse", "HEAD") == FORMAL_COMMIT, "Formal Conjectures commit mismatch")
    require((formal / "lean-toolchain").read_text().strip() == LEAN_RELEASE, "toolchain mismatch")
    raw = (formal / "lake-manifest.json").read_bytes()
    require(digest(raw) == EXPECTED_MANIFEST, "lake dependency manifest changed")
    recorded = {row["name"]: row["rev"] for row in json.loads(raw)["packages"]}
    require(recorded == PACKAGES, "pinned package revisions changed")
    if check_packages:
        installed = {key: git(formal / ".lake/packages" / key, "rev-parse", "HEAD") for key in PACKAGES}
        require(installed == PACKAGES, "installed package revisions differ")
    return {"formal": FORMAL_COMMIT, "manifest_sha256": digest(raw), "packages": recorded}


def sandbox_prefix(formal, checker, toolchain, output, working_dir):
    # Allow writes to the disposable project build, verdict directory and private /tmp.
    # Omit host home, Actions service files and environment variables. There is no network interface.
    args = ["sudo", "-n", "/usr/bin/bwrap", "--die-with-parent", "--new-session", "--unshare-pid",
            "--unshare-net", "--unshare-ipc", "--unshare-uts", "--clearenv", "--cap-drop", "ALL",
            "--cap-add", "CAP_SETUID", "--cap-add", "CAP_SETGID", "--cap-add", "CAP_SETPCAP",
            "--ro-bind", "/usr", "/usr"]
    for path in ("/bin", "/lib", "/lib64", "/sbin"):
        if os.path.islink(path):
            args.extend(["--symlink", os.readlink(path), path])
        elif os.path.isdir(path):
            args.extend(["--ro-bind", path, path])
    for path in ("/etc/ld.so.cache", "/etc/passwd", "/etc/group", "/etc/alternatives"):
        if os.path.exists(path):
            args.extend(["--ro-bind", path, path])
    protected = []
    for child in sorted(formal.iterdir()):
        if child.is_dir() and child.name not in (".git", ".lake", "OMAStatements", "OMAReductions"):
            protected.extend(["--ro-bind", str(child), "/formal/" + child.name])
    for subpath in (".git", ".lake/packages", "lake-manifest.json", "lean-toolchain"):
        protected.extend(["--ro-bind", str(formal / subpath), "/formal/" + subpath])
    return [*args, "--dev", "/dev", "--proc", "/proc", "--tmpfs", "/tmp", "--dir", "/home/check",
            "--ro-bind", str(toolchain), "/runtime", "--bind", str(formal), "/formal",
            *protected,
            "--ro-bind", str(checker), "/checker", "--bind", str(output), "/out",
            "--setenv", "PATH", "/runtime/bin:/usr/bin:/bin", "--setenv", "HOME", "/home/check",
            "--setenv", "LANG", "C.UTF-8", "--setenv", "OMA_FC", "/formal",
            "--setenv", "GIT_CONFIG_NOSYSTEM", "1", "--setenv", "GIT_CONFIG_GLOBAL", "/dev/null",
            "--chdir", working_dir, "--", "/usr/bin/setpriv", "--reuid", str(os.getuid()),
            "--regid", str(os.getgid()), "--clear-groups", "--no-new-privs", "--inh-caps=-all",
            "--ambient-caps=-all", "--bounding-set=-all", "--"]


def run_check(packet, results):
    request = validate_request(packet)
    checker, formal = Path("checker").resolve(), Path("formal").resolve()
    comparison = inspect_trusted_sources(checker, request)
    write_json(results / "canonical-before.json", comparison)
    inspect_runtime(formal, False)
    proof_path = request["expected_lint"]["file"]
    require(not git(checker, "ls-tree", "HEAD", "--", proof_path), "proof already exists at canonical source pin")
    proof = checker / proof_path
    proof.parent.mkdir(exist_ok=True)
    require(not proof.exists() and not proof.is_symlink(), "unexpected pre-existing candidate")
    shutil.copyfile(packet / "candidate.lean", proof)
    shutil.copyfile(proof, results / "candidate.lean")
    toolchain = Path(subprocess.check_output([str(Path.home() / ".elan/bin/elan"), "which", "lean"],
                                             cwd=formal, text=True).strip()).resolve().parents[1]
    require((toolchain / "bin/lean").is_file(), "installed compiler unavailable")
    # Only trusted upstream package acquisition may access the network.
    env = {"PATH": str(toolchain / "bin") + ":/usr/bin:/bin", "HOME": str(Path.home()),
           "LANG": "C.UTF-8", "GIT_TERMINAL_PROMPT": "0", "GIT_CONFIG_GLOBAL": "/dev/null"}
    with (formal / ".w07-check.lock").open("w") as lock:
        fcntl.flock(lock.fileno(), fcntl.LOCK_EX)
        require(invoke(["lake", "exe", "cache", "get"], formal, results, "mathlib-cache", env, 1000) == 0,
                "cache acquisition failed")
        snapshot = inspect_runtime(formal, True)
        write_json(results / "runtime-before.json", snapshot)
        verdict_dir = results.parent / "private-w07-verdict"
        verdict_dir.mkdir(mode=0o700)
        private = sandbox_prefix(formal, checker, toolchain, verdict_dir, "/checker")
        isolation_check = (
            "import os,pathlib; s=dict(line.split(':',1) for line in pathlib.Path('/proc/self/status').read_text().splitlines() if ':' in line); "
            "assert os.getuid()!=0 and s['NoNewPrivs'].strip()=='1'; "
            "assert all(int(s[k].strip(),16)==0 for k in ('CapEff','CapPrm','CapBnd')); "
            "assert not any(k.startswith(('GITHUB_','ACTIONS_','RUNNER_','GH_')) for k in os.environ); "
            "assert set(os.listdir('/sys'))==set() if os.path.isdir('/sys') else True; "
            "assert all(x.split(':')[0].strip()=='lo' for x in pathlib.Path('/proc/net/dev').read_text().splitlines()[2:]); "
            "print('unprivileged process, zero capabilities, no external network interfaces or Actions environment')"
        )
        require(invoke(private + ["python3", "-I", "-c", isolation_check], checker, results, "isolation", env, 60) == 0,
                "isolated runner preflight failed")
        require(invoke(private + ["lean", "--version"], checker, results, "compiler", env, 60) == 0,
                "isolated Lean did not start")
        version = (results / "compiler.stdout.log").read_text()
        require("version 4.33.1" in version and LEAN_REV[:8] in version, "compiler identity mismatch")
        require(invoke(private + ["lean", "--githash"], checker, results, "compiler-revision", env, 60) == 0
                and (results / "compiler-revision.stdout.log").read_text().strip() == LEAN_REV,
                "full compiler revision mismatch")
        require(invoke(private + ["python3", "-I", "tools/lint.py", proof_path, "data/catalog.json"],
                       checker, results, "lint", env, 60) == 0, "official lint rejected this proof")
        inspect_lint(read_json(results / "lint.stdout.log"), request["expected_lint"])
        rc = invoke(private + ["bash", "tools/check.sh", proof_path, "/out/verdict.json"],
                    checker, results, "official-check", env, 3150)
        original = verdict_dir / "verdict.json"
        require(original.is_file() and not original.is_symlink(), "missing regular official verdict")
        shutil.copyfile(original, results / "verdict.json")
        verdict = read_json(results / "verdict.json")
        after = inspect_trusted_sources(checker, request)
        write_json(results / "canonical-after.json", after)
        require(comparison == after, "canonical sources changed during checking")
        checked_file(checker, proof_path, {"sha256": request["proof_sha256"]})
        staged = {}
        for path, sha in request["canonical_inputs"].items():
            source = Path(path)
            lib, prefix = ("OMAStatements", "S_") if source.parent.name == "statements" else ("OMAReductions", "R_")
            module = lib + "/" + prefix + re.sub(r"[^A-Za-z0-9]", "_", source.stem) + ".lean"
            if (formal / module).exists() or path == request["expected_lint"]["prerequisite"]:
                staged[path] = checked_file(formal, module, {"sha256": sha})
        write_json(results / "staged-canonical-inputs.json", staged)
        runtime_after = inspect_runtime(formal, True)
        write_json(results / "runtime-after.json", runtime_after)
        require(runtime_after == snapshot, "runtime revisions changed during checking")
        write_json(results / "outcome.json", {"official_verdict": verdict.get("verdict"),
                   "official_exit_code": rc, "proof_sha256": request["proof_sha256"]})
        axioms = accepted_axioms(verdict, request["expected_lint"], rc)
    return {"verdict": "accepted", "axioms": axioms, "official_exit_code": rc, "target": request["target_id"],
            "proof_sha256": request["proof_sha256"], "checker_commit": request["checker_commit"],
            "head_sha": os.environ.get("GITHUB_SHA"), "run_id": os.environ.get("GITHUB_RUN_ID")}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("preflight", "check"))
    parser.add_argument("packet", type=Path)
    args = parser.parse_args()
    if args.action == "preflight":
        print("checker_commit=" + validate_request(args.packet)["checker_commit"])
        return
    results = Path("results").resolve()
    results.mkdir(exist_ok=True)
    try:
        status = run_check(args.packet.resolve(), results)
    except Exception as error:
        write_json(results / "result.json", {"status": "check_did_not_pass", "detail": str(error)})
        raise
    write_json(results / "result.json", status)
    print(json.dumps(status, sort_keys=True))


if __name__ == "__main__":
    main()
