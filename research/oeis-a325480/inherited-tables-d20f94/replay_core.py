#!/usr/bin/env python3
"""Compile and independently kernel-check six pinned dependencies of the inherited oracle."""
import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("repo", type=Path, help="math-work checkout containing the source commit")
args = parser.parse_args()
receipt = json.loads((Path(__file__).with_name("verification.json")).read_text())
archive = receipt["cofactor_archive"]
raw = subprocess.check_output(["git", "-C", str(args.repo), "show", receipt["source_commit"] + ":" + archive["path"]])
if hashlib.sha256(raw).hexdigest() != archive["sha256"]:
    raise ValueError("cofactor input archive digest differs")
compiler = shutil.which("lean")
if compiler is None:
    raise RuntimeError("put the pinned Lean release on PATH")
version = subprocess.check_output([compiler, "--version"], text=True).strip()
if version != receipt["compiler"]:
    raise RuntimeError("expected " + receipt["compiler"])
release = Path(subprocess.check_output([compiler, "--print-prefix"], text=True).strip())
arts = {}
lib = release / "lib/lean"
for public in [lib / "Init.olean", *sorted((lib / "Init").rglob("*.olean"))]:
    module = ".".join(public.relative_to(lib).with_suffix("").parts)
    code = public.with_suffix(".ir")
    sets = [[public, Path(str(public) + ".server"), Path(str(public) + ".private")],
            [Path(str(code) + ".sig"), code]]
    arts[module] = [[str(path) for path in group if path.is_file()] for group in sets]

with tempfile.TemporaryDirectory() as folder, tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz") as packet:
    out = Path(folder)
    env = dict(os.environ, LEAN_PATH=str(out), LEAN_NUM_THREADS="1", MALLOC_ARENA_MAX="1")
    env["PATH"] = str(release / "bin") + os.pathsep + env.get("PATH", "")
    for row in receipt["core_modules"]:
        name = row["name"]
        src = packet.extractfile(name + ".lean").read()
        if hashlib.sha256(src).hexdigest() != row["source_sha256"]:
            raise ValueError("different source bytes for " + name)
        (out / (name + ".lean")).write_bytes(src)
        setup = out / (name + ".setup.json")
        setup.write_text(json.dumps({"name": name, "isModule": False, "importArts": arts,
                                    "dynlibs": [], "plugins": [], "options": {}}))
        obj = out / (name + ".olean")
        subprocess.run([compiler, "--setup=" + setup.name, "--root=.", "-DElab.async=false",
                        "-j1", "-M1350", "-DwarningAsError=true", "-o", obj.name, name + ".lean"],
                       cwd=out, env=env, check=True)
        if not obj.stat().st_size:
            raise RuntimeError("empty compiler output for " + name)
        subprocess.run([release / "bin/leanchecker", name], cwd=out, env=env, check=True)
        print(name + " passed compiler and independent kernel checker", flush=True)
        arts[name] = [[str(obj)], []]
