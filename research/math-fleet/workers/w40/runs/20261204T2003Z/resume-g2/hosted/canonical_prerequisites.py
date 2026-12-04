"""Compile the original five reductions and their original Erdos107 base.

Pass an upstream Git checkout, the pinned mathlib-backed Formal Conjectures project,
the kernel executable, and an empty work directory. Set LEAN_PATH to the package
dependency paths for the Formal Conjectures project before invoking this script.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

HERE = Path(__file__).resolve().parent
CHECKER = HERE.parent.parent / "checker"


def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args], text=True).strip()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ["upstream", "formal_conjectures", "lean", "build"]:
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    official = args.upstream.resolve()
    fc = args.formal_conjectures.resolve()
    lean = args.lean.resolve()
    build = args.build.resolve()
    build.mkdir(parents=True, exist_ok=True)
    formal = json.loads((CHECKER / "formal-source-provenance.json").read_bytes())
    deps = json.loads((CHECKER / "canonical-prerequisites.json").read_bytes())
    entries = [(fc, formal["path"], formal["path"], formal["git_blob"])]
    for d in reversed(deps["prerequisites"]):
        path = d["path"]
        module = "OMAReductions/R_" + Path(path).stem.replace(".", "_") + ".lean"
        entries.append((official, path, module, d["git_blob"]))

    paths = [str(build), str(fc / ".lake/build/lib/lean"), os.environ.get("LEAN_PATH", "")]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(paths))
    receipt = {
        "upstream_checkout": git(official, "rev-parse", "HEAD"),
        "archived_checker_commit": deps["checker_commit"],
        "formal_conjectures": git(fc, "rev-parse", "HEAD"),
        "mathlib": git(fc / ".lake/packages/mathlib", "rev-parse", "HEAD"),
        "toolchain": subprocess.check_output([str(lean), "--version"], text=True).strip(),
        "sources": [],
    }
    if receipt["formal_conjectures"] != formal["formal_commit"]:
        raise ValueError("Formal Conjectures commit mismatch")

    for repo, path, module, blob in entries:
        data = (repo / path).read_bytes()
        git_hash = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        if git(repo, "rev-parse", "HEAD:" + path) != blob or git_hash != blob:
            raise ValueError("Original source blob mismatch: " + path)
        if repo == official and data != (CHECKER / "inputs" / path).read_bytes():
            raise ValueError("Archived reduction differs from current upstream: " + path)
        source = build / module
        source.parent.mkdir(parents=True, exist_ok=True)
        source.write_bytes(data)
        obj = Path(module).with_suffix(".olean")
        command = [str(lean), "-j1", "-DElab.async=false", "-DautoImplicit=true",
                   "-DrelaxedAutoImplicit=true", "-s", "131072", "-o", str(obj), module]
        start = time.monotonic()
        process = subprocess.run(command, cwd=build, env=env, text=True, capture_output=True)
        row = {"source": path, "module": module, "git_blob": blob, "source_sha256": digest(data),
               "command": command, "exit_code": process.returncode, "stdout": process.stdout,
               "stderr": process.stderr, "elapsed_seconds": round(time.monotonic() - start, 3)}
        if process.returncode == 0:
            row["olean_sha256"] = digest((build / obj).read_bytes())
        receipt["sources"].append(row)
        (build / "prerequisite-receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
        print(module, process.returncode, flush=True)
        if process.returncode:
            raise SystemExit(process.returncode)


if __name__ == "__main__":
    main()
