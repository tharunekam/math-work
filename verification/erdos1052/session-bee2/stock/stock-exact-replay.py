"""Run the original OMA checker on the four immutable E1052 candidates."""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
PINS = json.loads((HERE / "stock-source-manifest.json").read_text())


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", required=True, help="exact canonical base commit")
    parser.add_argument("--candidate", required=True, help="exact clean four-file fork commit")
    parser.add_argument("--formal", required=True, type=Path, help="pinned Formal Conjectures checkout with its cache")
    parser.add_argument("--result", required=True, type=Path, help="output directory for receipts")
    parser.add_argument("--checkout", type=Path, help="existing sparse checkout at the base or candidate")
    parser.add_argument("--preflight", action="store_true", help="validate source, trusted files and pins without running the proof checker")
    args = parser.parse_args()
    for value in (args.base, args.candidate):
        if not re.fullmatch("[0-9a-f]{40}", value):
            parser.error("base and candidate must be complete lowercase commit IDs")
    result = args.result.resolve()
    result.mkdir(parents=True, exist_ok=True)
    if (result / "receipt.json").exists():
        parser.error("the result directory already contains a receipt")
    checkout = args.checkout.resolve() if args.checkout else result / "canonical"
    formal = args.formal.resolve()
    environment = dict(os.environ, OMA_FC=str(formal))
    commands = []
    receipt = {
        "started_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "base": args.base,
        "candidate": args.candidate,
        "formal": PINS["formal_commit"],
        "mathlib": PINS["mathlib_commit"],
        "lean": PINS["lean_commit"],
        "source_manifest_sha256": digest((HERE / "stock-source-manifest.json").read_bytes()),
        "runner_sha256": digest(Path(__file__).read_bytes()),
        "checker_environment": {key: os.environ.get(key) for key in
                                ("OMA_NO_LOCAL_CHECKS", "OMA_FC_TEMPLATE", "OMA_FC_SHARED_SOURCES",
                                 "OMA_CHECK_GIT_SOURCE", "LEAN_PATH", "LEAN_SYSROOT")},
        "commands": commands,
        "files": [],
        "state": "incomplete",
    }

    def checkpoint():
        (result / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")

    def run(argv, cwd, label, required=True):
        start = time.monotonic()
        process = subprocess.run([str(x) for x in argv], cwd=cwd, env=environment,
                                 stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        (result / (label + ".stdout")).write_bytes(process.stdout)
        (result / (label + ".stderr")).write_bytes(process.stderr)
        record = {
            "command": [str(x) for x in argv], "cwd": str(cwd),
            "exit_code": process.returncode,
            "seconds": round(time.monotonic() - start, 3),
            "stdout": label + ".stdout", "stderr": label + ".stderr",
            "stdout_sha256": digest(process.stdout), "stderr_sha256": digest(process.stderr),
        }
        commands.append(record)
        checkpoint()
        print(label, "exit", process.returncode, "seconds", record["seconds"], flush=True)
        if required:
            process.check_returncode()
        return process

    def git(args_list, label):
        return run(["git", "-C", checkout, *args_list], HERE, label).stdout.decode().strip()

    def snapshot(paths):
        entries = {}
        for path in paths:
            raw = (checkout / path).read_bytes()
            entries[path] = {"bytes": len(raw), "sha256": digest(raw)}
        return entries

    try:
        if not (checkout / ".git").exists():
            checkout.mkdir(parents=True, exist_ok=True)
            run(["git", "init", checkout], HERE, "git-init")
            git(["remote", "add", "origin", "https://github.com/lefttosolve2/open-math-agents.git"], "git-remote")
            git(["config", "core.sparseCheckout", "true"], "git-sparse")
            patterns = {"/tools/", "/data/"}
            for binding in PINS["files"]:
                patterns.add("/" + binding["path"])
                pieces = Path(binding["path"]).stem.split(".")
                for i, piece in enumerate(pieces[:-1]):
                    if re.fullmatch("R[0-9]+", piece):
                        patterns.add("/reductions/" + ".".join(pieces[:i+1]) + ".lean")
            (checkout / ".git/info/sparse-checkout").write_text("\n".join(sorted(patterns)) + "\n")
            git(["fetch", "--no-tags", "--filter=blob:none", "--depth=1", "origin", args.base], "fetch-base")
            git(["checkout", "--detach", args.base], "checkout-base")
        observed_head = git(["rev-parse", "HEAD"], "checkout-head")
        if observed_head not in (args.base, args.candidate):
            raise ValueError("The checker checkout is at a different commit")
        present = run(["git", "-C", checkout, "cat-file", "-e", args.candidate + "^{commit}"],
                      HERE, "candidate-object", required=False)
        if present.returncode != 0:
            git(["fetch", "--no-tags", "--filter=blob:none", "--depth=32",
                 "https://github.com/tharunekam/open-math-agents.git", args.candidate], "fetch-candidate")
        git(["merge-base", "--is-ancestor", args.base, args.candidate], "candidate-ancestry")
        diff = git(["diff", "--name-status", args.base, args.candidate], "candidate-diff")
        expected_paths = {row["path"] for row in PINS["files"]}
        expected_diff = {"A\t" + path for path in expected_paths}
        if set(diff.splitlines()) != expected_diff:
            raise ValueError("The candidate diff differs from the four recorded additions")
        receipt["checkout_initial_head"] = observed_head
        if observed_head != args.candidate:
            git(["checkout", "--detach", args.candidate], "checkout-candidate")
            observed_head = git(["rev-parse", "HEAD"], "candidate-head")
        if observed_head != args.candidate:
            raise ValueError("The checker checkout is not at the exact candidate commit")
        receipt["checkout_head"] = observed_head
        for index, binding in enumerate(PINS["files"], 1):
            path = binding["path"]
            raw = run(["git", "-C", checkout, "show", args.candidate + ":" + path],
                      HERE, f"source-{index}").stdout
            blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
            if digest(raw) != binding["expected_sha256"] or blob != binding["git_blob"]:
                raise ValueError("Candidate source mismatch for " + path)
            destination = checkout / path
            destination.parent.mkdir(parents=True, exist_ok=True)
            if destination.exists() and destination.read_bytes() != raw:
                raise ValueError("Working source differs from the exact candidate at " + path)
            destination.write_bytes(raw)
            receipt["files"].append({**binding, "bytes": len(raw)})
        trusted_paths = sorted(
            file.relative_to(checkout).as_posix()
            for directory in ("tools", "data", "reductions")
            for file in (checkout / directory).rglob("*")
            if file.is_file() and file.relative_to(checkout).as_posix() not in expected_paths
        )
        for index, path in enumerate(trusted_paths):
            expected = git(["rev-parse", args.base + ":" + path], f"trusted-id-{index}")
            raw = (checkout / path).read_bytes()
            if hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() != expected:
                raise ValueError("Trusted checkout differs from the canonical base at " + path)
        trusted = snapshot(trusted_paths)
        (result / "trusted-inputs.json").write_text(json.dumps(trusted, indent=2) + "\n")
        receipt["trusted_inputs_sha256"] = digest((result / "trusted-inputs.json").read_bytes())
        catalogue = json.loads((checkout / "data/catalog.json").read_text())
        if catalogue["meta"]["upstreamCommit"] != PINS["formal_commit"]:
            raise ValueError("The current catalogue requires a different Formal Conjectures revision")
        observed_formal = run(["git", "-C", formal, "rev-parse", "HEAD"], HERE, "formal-pin").stdout.decode().strip()
        if observed_formal != PINS["formal_commit"]:
            raise ValueError("Unexpected Formal Conjectures revision")
        formal_changes = run(["git", "-C", formal, "diff", "--name-only", "HEAD", "--", ".",
                              ":(exclude)lakefile.toml"], HERE, "formal-source-integrity").stdout
        if formal_changes.strip():
            raise ValueError("Tracked Formal Conjectures sources differ from the pinned commit")
        manifest = json.loads((formal / "lake-manifest.json").read_text())
        package_bindings = []
        for index, package in enumerate(manifest["packages"]):
            directory = formal / ".lake/packages" / package["name"]
            observed = run(["git", "-C", directory, "rev-parse", "HEAD"], HERE,
                           f"package-{index}-pin").stdout.decode().strip()
            if observed != package["rev"]:
                raise ValueError("Unexpected package revision for " + package["name"])
            changes = run(["git", "-C", directory, "diff", "--name-only", "HEAD", "--"],
                          HERE, f"package-{index}-integrity").stdout
            if changes.strip():
                raise ValueError("Tracked package sources differ from the pinned commit: " + package["name"])
            package_bindings.append({"name": package["name"], "revision": observed})
        if next(row["revision"] for row in package_bindings if row["name"] == "mathlib") != PINS["mathlib_commit"]:
            raise ValueError("Unexpected Mathlib revision")
        receipt["packages"] = package_bindings
        version = run(["lean", "--version"], HERE, "lean-version").stdout.decode()
        if PINS["lean_commit"] not in version:
            raise ValueError("Unexpected Lean release")
        receipt["lean_version"] = version.strip()
        for index, binding in enumerate(PINS["files"], 1):
            lint = run(["python3", "-I", "tools/lint.py", binding["path"], "data/catalog.json"],
                       checkout, f"lint-{index}")
            parsed = json.loads(lint.stdout)
            if not parsed["ok"] or parsed["errors"]:
                raise ValueError("Official lint did not accept " + binding["path"])
            receipt["files"][index-1]["lint"] = parsed
        if args.preflight:
            receipt["state"] = "preflight-passed"
            return
        for index, binding in enumerate(PINS["files"], 1):
            verdict_file = result / f"stock-{index}.json"
            process = run(["bash", "tools/check.sh", binding["path"], verdict_file],
                          checkout, f"stock-{index}", required=False)
            verdict = json.loads(verdict_file.read_bytes()) if verdict_file.is_file() else None
            receipt["files"][index-1]["stock_verdict"] = verdict
            checkpoint()
            if process.returncode != 0 or not verdict or verdict.get("verdict") != "accepted":
                raise ValueError("The original checker did not accept " + binding["path"])
            if verdict["target"] != receipt["files"][index-1]["lint"]["target"]:
                raise ValueError("The checker verdict names a different target")
            if digest((checkout / binding["path"]).read_bytes()) != binding["expected_sha256"]:
                raise ValueError("Source changed during replay")
            if snapshot(trusted_paths) != trusted:
                raise ValueError("Trusted source changed during replay")
        receipt["state"] = "accepted"
    except Exception as error:
        receipt["failure"] = {"type": type(error).__name__, "message": str(error)}
        raise
    finally:
        receipt["finished_utc"] = datetime.datetime.now(datetime.timezone.utc).isoformat()
        checkpoint()


if __name__ == "__main__":
    main()
