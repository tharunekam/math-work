"""Revalidate immutable E1191 endpoint files with the current unchanged stock checker."""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time
import traceback

HERE = Path(__file__).resolve().parent
PINS = json.loads((HERE / "config.json").read_text())
UTC = datetime.timezone.utc

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=("prepare", "check"))
    parser.add_argument("--workspace", required=True, type=Path)
    parser.add_argument("--results", required=True, type=Path)
    args = parser.parse_args()
    workspace, results = args.workspace.resolve(), args.results.resolve()
    workspace.mkdir(parents=True, exist_ok=True)
    results.mkdir(parents=True, exist_ok=True)
    canonical, formal = workspace / "canonical", workspace / "formal"
    receipt_path = results / "receipt.json"
    if args.phase == "prepare":
        if receipt_path.exists():
            raise ValueError("Refusing to replace an existing receipt")
        receipt = {
            "kind": "current_stock_checker_revalidation",
            "session": PINS["session"], "problem": PINS["problem"],
            "candidate": PINS["candidate"], "pins": PINS,
            "started_utc": datetime.datetime.now(UTC).isoformat(),
            "harness_commit": os.environ.get("GITHUB_SHA"),
            "harness_sha256": digest(Path(__file__).read_bytes()),
            "config_sha256": digest((HERE / "config.json").read_bytes()),
            "run_url": "https://github.com/" + os.environ.get("GITHUB_REPOSITORY", "")
                       + "/actions/runs/" + os.environ.get("GITHUB_RUN_ID", ""),
            "state": "incomplete", "commands": [], "files": [],
        }
    else:
        receipt = json.loads(receipt_path.read_text())
        if receipt["state"] != "prepared" or receipt["pins"] != PINS:
            raise ValueError("The exact prepared receipt is required")
    env = dict(os.environ, OMA_FC=str(formal), OMA_CHECK_GIT_SOURCE="1")

    def checkpoint():
        receipt_path.write_text(json.dumps(receipt, indent=2) + "\n")

    def run(argv, cwd, label, required=True, timeout=600):
        argv = [str(x) for x in argv]
        start = time.monotonic()
        try:
            proc = subprocess.run(argv, cwd=cwd, env=env, stdout=subprocess.PIPE,
                                  stderr=subprocess.PIPE, timeout=timeout)
            rc, out, err = proc.returncode, proc.stdout, proc.stderr
        except subprocess.TimeoutExpired as error:
            rc, out, err = 124, error.stdout or b"", error.stderr or b""
        (results / (label + ".stdout")).write_bytes(out)
        (results / (label + ".stderr")).write_bytes(err)
        receipt["commands"].append({
            "command": argv, "cwd": str(cwd), "exit_code": rc,
            "seconds": round(time.monotonic() - start, 3),
            "stdout": label + ".stdout", "stderr": label + ".stderr",
            "stdout_sha256": digest(out), "stderr_sha256": digest(err),
        })
        checkpoint()
        print(label, "exit", rc, flush=True)
        if required and rc:
            raise RuntimeError(label + " exited " + str(rc))
        return rc, out

    def git(directory, argv, label, required=True):
        return run(["git", "-C", directory, *argv], workspace, label, required)

    def textgit(directory, argv, label):
        return git(directory, argv, label)[1].decode().strip()

    def trusted_snapshot():
        return {
            path.relative_to(canonical).as_posix(): {
                "bytes": path.stat().st_size, "sha256": digest(path.read_bytes())
            }
            for directory in ("tools", "data")
            for path in sorted((canonical / directory).rglob("*")) if path.is_file()
        }

    try:
        if env.get("OMA_NO_LOCAL_CHECKS", "0") != "0":
            raise RuntimeError("The runner disables local checks")
        if any(env.get(name) for name in
               ("OMA_FC_TEMPLATE", "OMA_FC_SHARED_SOURCES", "LEAN_PATH", "LEAN_SYSROOT")):
            raise RuntimeError("Unexpected inherited compiler or template override")
        if args.phase == "prepare":
            run(["git", "init", canonical], workspace, "canonical-init")
            git(canonical, ["remote", "add", "origin",
                            "https://github.com/lefttosolve2/open-math-agents.git"], "canonical-origin")
            git(canonical, ["config", "remote.origin.promisor", "true"], "origin-promisor")
            git(canonical, ["config", "remote.origin.partialclonefilter", "blob:none"], "origin-filter")
            git(canonical, ["sparse-checkout", "init", "--no-cone"], "canonical-sparse-init")
            git(canonical, ["sparse-checkout", "set", "--no-cone", "/tools/", "/data/"],
                "canonical-sparse-paths")
            git(canonical, ["fetch", "--no-tags", "--filter=blob:none", "--depth=1",
                            "origin", "refs/heads/main"], "fetch-current-main")
            base = textgit(canonical, ["rev-parse", "FETCH_HEAD"], "base-sha")
            git(canonical, ["checkout", "--detach", base], "checkout-current-main")
            receipt["upstream_base"] = base
            receipt["upstream_tree"] = textgit(canonical, ["rev-parse", "HEAD^{tree}"], "base-tree")
            git(canonical, ["ls-tree", "-r", base, "--", "tools", "data"],
                "canonical-checker-tree")
            if json.loads((canonical / "data/catalog.json").read_text())["meta"]["upstreamCommit"] != PINS["formal"]:
                raise ValueError("The current catalogue changed the FormalConjectures pin")
            git(canonical, ["remote", "add", "candidate",
                            "https://github.com/tharunekam/open-math-agents.git"], "candidate-remote")
            git(canonical, ["config", "remote.candidate.promisor", "true"], "candidate-promisor")
            git(canonical, ["config", "remote.candidate.partialclonefilter", "blob:none"], "candidate-filter")
            git(canonical, ["fetch", "--no-tags", "--filter=blob:none", "--depth=1",
                            "candidate", PINS["candidate"]], "fetch-immutable-candidate")
            for number, binding in enumerate(PINS["files"], 1):
                path = binding["path"]
                raw = git(canonical, ["show", PINS["candidate"] + ":" + path],
                          "candidate-source-" + str(number))[1]
                if blob(raw) != binding["blob"]:
                    raise ValueError("Candidate blob mismatch: " + path)
                if binding["canonical_prerequisite"]:
                    existing = git(canonical, ["show", base + ":" + path],
                                   "canonical-prerequisite")[1]
                    if existing != raw:
                        raise ValueError("Canonical prerequisite changed")
                target = canonical / path
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(raw)
                saved = results / "sources" / path
                saved.parent.mkdir(parents=True, exist_ok=True)
                saved.write_bytes(raw)
                receipt["files"].append(dict(binding, bytes=len(raw), sha256=digest(raw)))
            proof = PINS["files"][1]["path"]
            git(canonical, ["add", "--sparse", "--", proof], "stage-exact-proof")
            message = ("[problem-" + PINS["problem"] + "][" + PINS["session"] + "] "
                       "checkpoint: local current-base checker overlay | remaining sorrys: 0")
            git(canonical, ["-c", "user.name=Swarm verification", "-c",
                            "user.email=87104995+tharunekam@users.noreply.github.com",
                            "commit", "--allow-empty", "-m", message], "local-checker-overlay")
            receipt["check_commit"] = textgit(canonical, ["rev-parse", "HEAD"], "check-commit")
            changed = textgit(canonical, ["diff", "--name-only", base, "HEAD"], "overlay-diff")
            if changed not in ("", proof):
                raise ValueError("The local overlay changed more than the exact H1 file")
            if textgit(canonical, ["rev-parse", "HEAD^1"], "overlay-parent") != base:
                raise ValueError("Stock prerequisite staging would read the wrong base")
            trusted = trusted_snapshot()
            (results / "trusted-inputs.json").write_text(json.dumps(trusted, indent=2) + "\n")
            receipt["trusted_inputs_sha256"] = digest((results / "trusted-inputs.json").read_bytes())
            run(["git", "init", formal], workspace, "formal-init")
            git(formal, ["remote", "add", "origin",
                         "https://github.com/google-deepmind/formal-conjectures.git"], "formal-origin")
            git(formal, ["fetch", "--no-tags", "--depth=1", "origin", PINS["formal"]], "fetch-formal")
            git(formal, ["checkout", "--detach", PINS["formal"]], "checkout-formal")
            if (formal / "lean-toolchain").read_text().strip() != PINS["toolchain"]:
                raise ValueError("Unexpected Lean toolchain")
            receipt["state"] = "prepared"
        else:
            version = run(["lean", "--version"], formal, "lean-version")[1].decode().strip()
            receipt["lean_version"] = version
            if "version 4.33.1" not in version:
                raise ValueError("Unexpected Lean version")
            if textgit(formal, ["rev-parse", "HEAD"], "formal-pin") != PINS["formal"]:
                raise ValueError("FormalConjectures revision changed")
            run(["lake", "exe", "cache", "get"], formal, "mathlib-cache", timeout=1800)
            manifest = json.loads((formal / "lake-manifest.json").read_text())
            packages = []
            for number, package in enumerate(manifest["packages"], 1):
                folder = formal / ".lake/packages" / package["name"]
                revision = textgit(folder, ["rev-parse", "HEAD"], "package-" + str(number))
                if revision != package["rev"]:
                    raise ValueError("Dependency revision mismatch: " + package["name"])
                if textgit(folder, ["diff", "--name-only", "HEAD", "--"],
                           "package-integrity-" + str(number)):
                    raise ValueError("Dependency source changed: " + package["name"])
                packages.append({"name": package["name"], "revision": revision})
            receipt["packages"] = packages
            if next(p["revision"] for p in packages if p["name"] == "mathlib") != PINS["mathlib"]:
                raise ValueError("Mathlib pin mismatch")
            trusted = json.loads((results / "trusted-inputs.json").read_text())
            for number, binding in enumerate(receipt["files"], 1):
                path = binding["path"]
                run(["python3", "-I", "tools/proof_checkout.py", path], canonical,
                    "stage-prerequisites-" + str(number))
                if trusted_snapshot() != trusted:
                    raise ValueError("Trusted checker inputs changed")
                verdict_path = results / ("verdict-" + str(number) + ".json")
                rc, _ = run(["bash", "tools/check.sh", path, verdict_path], canonical,
                            "stock-" + str(number), required=False, timeout=3300)
                verdict = json.loads(verdict_path.read_text()) if verdict_path.exists() else None
                binding.update(checker_exit_code=rc, verdict=verdict)
                checkpoint()
                if rc or not verdict or verdict.get("verdict") != "accepted":
                    raise RuntimeError("The unchanged stock checker did not accept " + path)
                if verdict.get("file") != path or "OMA guard: ok" not in verdict.get("log", ""):
                    raise RuntimeError("Missing exact file binding or statement guard")
                if blob((canonical / path).read_bytes()) != binding["blob"]:
                    raise ValueError("Submission bytes changed during checking")
                if trusted_snapshot() != trusted:
                    raise ValueError("Trusted checker inputs changed during checking")
            if textgit(formal, ["diff", "--name-only", "HEAD", "--", ".",
                                ":(exclude)lakefile.toml"], "formal-source-integrity"):
                raise ValueError("Pinned FormalConjectures sources changed")
            receipt["state"] = "accepted"
    except Exception as error:
        receipt["state"] = "failed"
        receipt["failure"] = {"type": type(error).__name__, "message": str(error)}
        (results / "failure.txt").write_text(traceback.format_exc())
        raise
    finally:
        if args.phase == "check":
            library_inputs = {}
            for library in ("OMAReductions", "OMAStatements"):
                for path in sorted((formal / library).rglob("*.lean")):
                    rel = path.relative_to(formal).as_posix()
                    raw = path.read_bytes()
                    saved = results / "staged-library-sources" / rel
                    saved.parent.mkdir(parents=True, exist_ok=True)
                    saved.write_bytes(raw)
                    library_inputs[rel] = {"bytes": len(raw), "git_blob": blob(raw),
                                           "sha256": digest(raw)}
            (results / "staged-library-inputs.json").write_text(json.dumps(library_inputs, indent=2) + "\n")
        receipt["updated_utc"] = datetime.datetime.now(UTC).isoformat()
        checkpoint()

if __name__ == "__main__":
    main()
