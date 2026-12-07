"""Reproduce the W67 core replay in a fresh executor with Git, curl, tar and zstd."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

REPOSITORY = "https://github.com/tharunekam/math-work.git"
RAW = "https://raw.githubusercontent.com/tharunekam/math-work/"
RUN_PATH = Path("research/math-fleet/workers/w67/runs/w67-712-r47483022840")
ASSET = "lean-4.33.1-linux.tar.zst"
RELEASE = "https://github.com/leanprover/lean4/releases/download/v4.33.1/" + ASSET
SHA256 = "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"


def run(*args, cwd=None):
    subprocess.run(list(args), cwd=cwd, check=True)


def download(url, target):
    target.parent.mkdir(parents=True, exist_ok=True)
    tmp = target.with_suffix(target.suffix + ".download")
    run("curl", "-fsSL", "--retry", "2", "--max-time", "600", "-o", str(tmp), url)
    tmp.replace(target)


def file_hash(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def compiler(work):
    archive = work / ASSET
    if not archive.exists() or file_hash(archive) != SHA256:
        download(RELEASE, archive)
    if file_hash(archive) != SHA256:
        raise RuntimeError("Official release archive SHA-256 mismatch")
    program = work / "lean-4.33.1-linux" / "bin" / "lean"
    run("tar", "--zstd", "-xf", str(archive), "--wildcards", "--wildcards-match-slash",
        "lean-4.33.1-linux/bin/lean", "lean-4.33.1-linux/lib/*.so*",
        "lean-4.33.1-linux/lib/lean/*.olean*", "lean-4.33.1-linux/lib/lean/*.ir", cwd=work)
    version = subprocess.check_output([str(program), "--version"], text=True).strip()
    if LEAN_COMMIT not in version or "4.33.1" not in version:
        raise RuntimeError("Compiler identity mismatch: " + version)
    print(version, flush=True)
    return program


def sources(work, commit):
    checkout = work / ("checkout-" + commit)
    checkout.mkdir(exist_ok=True)
    run("git", "init", "-q", cwd=checkout)
    run("git", "fetch", "--quiet", "--no-tags", "--depth=1", "--filter=tree:0",
        REPOSITORY, commit, cwd=checkout)
    actual = subprocess.check_output(["git", "rev-parse", "FETCH_HEAD"], cwd=checkout, text=True).strip()
    if actual != commit:
        raise RuntimeError("Fetched commit differs from the requested source")
    run("git", "update-ref", "refs/heads/w67-replay", commit, cwd=checkout)
    run("git", "symbolic-ref", "HEAD", "refs/heads/w67-replay", cwd=checkout)
    # Materialize files directly from the immutable raw endpoint. A concurrent
    # sparse Git restore can expose a temporarily empty file during checkout.
    path = checkout / RUN_PATH
    def fetch(relative):
        download(RAW + commit + "/" + str(RUN_PATH / relative), path / relative)
    manifest = "verification/replay/core-module-pins.json"
    fetch(manifest)
    with (path / manifest).open() as f:
        pins = json.load(f)
    if pins["lean_commit"] != LEAN_COMMIT:
        raise RuntimeError("The manifest requests a different compiler")
    files = ["verification/replay/check-core.py"] + [
        "FleetHelpers/" + item["name"] + ".lean" for item in pins["modules"]]
    with ThreadPoolExecutor(max_workers=5) as workers:
        list(workers.map(fetch, files))
    for item in pins["modules"]:
        data = (path / "FleetHelpers" / (item["name"] + ".lean")).read_bytes()
        oid = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        if oid != item["blob"]:
            raise RuntimeError("Source pin mismatch for " + item["name"])
    print("Verified source pins for", len(pins["modules"]), "modules at", actual, flush=True)
    return path


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--commit", required=True)
    p.add_argument("--workdir", required=True, type=Path)
    p.add_argument("--receipt", required=True, type=Path)
    p.add_argument("--emit-receipt", action="store_true")
    p.add_argument("--stream-modules", action="store_true", help="Emit each completed module and audit immediately")
    p.add_argument("--module", action="append", default=[], help="Verify this module and its imported dependencies")
    args = p.parse_args()
    if not re.fullmatch("[0-9a-f]{40}", args.commit):
        p.error("--commit must name an immutable full Git commit")
    work = args.workdir.resolve()
    work.mkdir(parents=True, exist_ok=True)
    tmp = work / "tmp"
    tmp.mkdir(exist_ok=True)
    os.environ["TMPDIR"] = str(tmp)
    os.environ["GIT_TERMINAL_PROMPT"] = "0"
    receipt = args.receipt.resolve()
    with ThreadPoolExecutor(max_workers=2) as workers:
        tool = workers.submit(compiler, work)
        staged = workers.submit(sources, work, args.commit)
        lean, directory = tool.result(), staged.result()
    runner = directory / "verification/replay/check-core.py"
    argv = [sys.executable, str(runner), "--lean", str(lean), "--receipt", str(receipt)]
    if args.stream_modules:
        argv.append("--stream-modules")
    for name in args.module:
        argv.extend(["--module", name])
    proc = subprocess.run(argv)
    if receipt.exists():
        data = json.loads(receipt.read_text())
        data["bootstrap"] = {"release": RELEASE, "sha256": SHA256, "lean_commit": LEAN_COMMIT,
            "pins_commit": args.commit, "runner_exit": proc.returncode}
        receipt.write_text(json.dumps(data, indent=2) + "\n")
        print("Receipt", data["status"], "with", len(data["modules"]), "module records", flush=True)
        if args.emit_receipt:
            print(json.dumps(data, separators=(",", ":")), flush=True)
    return proc.returncode


if __name__ == "__main__":
    raise SystemExit(main())