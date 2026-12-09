"""Rebuild and kernel-replay a target and its local imports from a math-work checkout.

    python3 replay_checkout.py /path/to/math-work Support26407BranchConclusion /tmp/replay

Install the official Lean 4.33.1 release and put its lean executable on PATH. The
script runs leanchecker from that same installation. For the Linux x86-64
release, --init-cache DIR optionally uses a byte-verified copy of stock Init.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time


PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
INIT_SHA256 = "88c7cdbab9b87114af31d7edc06a17edc98e24edb63bb1caa6f9fe97aa5b2a57"
MODULE = re.compile(r"[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*")
IMPORT = re.compile(r"^(?:(?:public|meta)\s+)*import\s+(.+)")


def file_hash(path):
    h = hashlib.sha256()
    with path.open("rb") as source:
        for block in iter(lambda: source.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def init_files(root):
    for p in sorted(root.rglob("*"), key=lambda entry: entry.relative_to(root).as_posix()):
        rel = p.relative_to(root).as_posix()
        if (rel.startswith("Init/") or rel.startswith("Init.")) and p.is_file():
            yield rel, p


def check_init(root):
    manifest = hashlib.sha256()
    count = 0
    for rel, p in init_files(root):
        manifest.update(f"{file_hash(p)}  {rel}\n".encode())
        count += 1
    if manifest.hexdigest() != INIT_SHA256:
        raise ValueError("Init cache differs from the pinned Linux x86-64 stock distribution")
    return {"files": count, "sha256": manifest.hexdigest()}


def save(path, data):
    temp = path.with_suffix(".json.tmp")
    temp.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    os.replace(temp, path)


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def source_closure(repo, revision, target):
    tree = git(repo, "ls-tree", "-rz", revision, "--", "lemmas")
    blobs = {}
    for record in tree.split(bytes(1)):
        if record:
            meta, path = record.split(b"\t", 1)
            blobs[os.fsdecode(path)] = meta.split()[2].decode()
    fmt = git(repo, "rev-parse", "--show-object-format").decode().strip()
    sources = {}

    def visit(name, active):
        if name in active:
            raise ValueError("cyclic local import: " + name)
        if name in sources:
            return
        rel = "lemmas/" + name.replace(".", "/") + ".lean"
        path = repo / rel
        data = path.read_bytes()
        blob = hashlib.new(fmt, b"blob " + str(len(data)).encode() + bytes(1) + data).hexdigest()
        if blob != blobs.get(rel):
            raise ValueError("local source differs from the stated Git commit: " + rel)
        for line in data.decode("utf-8").splitlines():
            match = IMPORT.match(line.split("--", 1)[0].strip())
            if match:
                for item in match[1].split():
                    if MODULE.fullmatch(item) and "lemmas/" + item.replace(".", "/") + ".lean" in blobs:
                        visit(item, active | {name})
        sources[name] = (Path(rel).relative_to("lemmas"), data, blob)

    visit(target, set())
    return sources


def expose_init(root, lib):
    lib.mkdir(parents=True)
    for source in root.glob("Init*"):
        if source.name != "Init" and not source.name.startswith("Init."):
            continue
        dest = lib / source.name
        try:
            dest.symlink_to(source, target_is_directory=source.is_dir())
        except OSError:
            if source.is_dir():
                shutil.copytree(source, dest)
            else:
                shutil.copyfile(source, dest)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("checkout", type=Path)
    cli.add_argument("module")
    cli.add_argument("receipts", type=Path)
    cli.add_argument("--init-cache", type=Path, help="stock Init artifacts from the pinned Linux x86-64 release")
    cli.add_argument("--retry-killed", type=int, default=0,
                     help="retry a kernel or compiler process terminated by SIGKILL this many times")
    args = cli.parse_args()
    if args.retry_killed < 0:
        cli.error("--retry-killed must be nonnegative")
    if not MODULE.fullmatch(args.module):
        cli.error("invalid module name")
    env = {**os.environ, "LEAN_NUM_THREADS": "1"}
    env.pop("LEAN_PATH", None)
    env.pop("LEAN_SYSROOT", None)
    release = subprocess.check_output(["lean", "--version"], env=env, text=True).strip()
    if PIN not in release:
        cli.error("Lean release commit mismatch: " + release)
    sysroot = Path(subprocess.check_output(["lean", "--print-prefix"], env=env, text=True).strip())
    checker = shutil.which("leanchecker", path=str(sysroot / "bin"))
    if not checker:
        cli.error("leanchecker is missing from the selected Lean installation")
    init_root = sysroot / "lib" / "lean"
    cache = None
    if args.init_cache:
        init_root = args.init_cache.resolve()
        cache = check_init(init_root)
    repo = args.checkout.resolve()
    revision = git(repo, "rev-parse", "HEAD").decode().strip()
    sources = source_closure(repo, revision, args.module)
    dest = args.receipts.resolve()
    dest.mkdir(parents=True, exist_ok=True)
    completed = []
    summary = {"source_commit": revision, "compiler": release, "target": args.module, "verified": completed}
    if cache:
        summary["stock_init_cache"] = cache
    save(dest / "summary.json", {**summary, "status": "running"})

    with tempfile.TemporaryDirectory(prefix="lean-grid-replay-") as temp:
        build = Path(temp)
        sparse = build / "kernel-sysroot"
        lib = sparse / "lib" / "lean"
        expose_init(init_root, lib)
        inputs, objects = build / "sources", build / "objects"
        inputs.mkdir()
        objects.mkdir()
        env["LEAN_PATH"] = os.pathsep.join((str(objects), str(lib)))
        for name, (rel, data, blob) in sources.items():
            src, target = inputs / rel, (objects / rel).with_suffix(".olean")
            src.parent.mkdir(parents=True, exist_ok=True)
            src.write_bytes(data)
            target.parent.mkdir(parents=True, exist_ok=True)
            trace = {"module": name, "source_commit": revision, "compiler": release,
                     "source_git_blob": blob, "source_sha256": hashlib.sha256(data).hexdigest()}
            stages = [
                ("compile", ["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true",
                             "-o", str(target), rel.as_posix()], env),
                ("kernel", [checker, "-v", name], {**env, "LEAN_SYSROOT": str(sparse)}),
            ]
            for step, cmd, stage_env in stages:
                for attempt in range(args.retry_killed + 1):
                    run = subprocess.run(cmd, cwd=inputs, env=stage_env, stdout=subprocess.PIPE,
                                         stderr=subprocess.STDOUT, text=True, errors="replace")
                    if run.returncode != -9 or attempt == args.retry_killed:
                        break
                    print(f"{name} {step} exited on SIGKILL, retry {attempt + 1}", flush=True)
                    time.sleep(min(2 ** attempt, 10))
                trace[step] = {"command": cmd, "exit": run.returncode, "output": run.stdout}
                if attempt:
                    trace[step]["prior_sigkill_exits"] = attempt
                if run.returncode or "sorryAx" in run.stdout:
                    save(dest / (name + ".json"), trace)
                    save(dest / "summary.json", {**summary, "status": "failed", "failed": name + " " + step})
                    raise SystemExit(name + " " + step + " failed: " + run.stdout)
            trace["olean_sha256"] = file_hash(target)
            save(dest / (name + ".json"), trace)
            completed.append(name)
            save(dest / "summary.json", {**summary, "status": "running"})
            print(f"[{len(completed)}/{len(sources)}] {name}", flush=True)
    save(dest / "summary.json", {**summary, "status": "passed"})


if __name__ == "__main__":
    main()
