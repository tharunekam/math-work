#!/usr/bin/env python3
"""Recompile the generated catalogue certificate and replay every new Lean object."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
EVIDENCE = "2a0ec0b82df94306d41d0324bbcd9e2c5cde9a95"
CATALOGUE = "4e60186097bb43fc61ea8c2b0c0188821a9df1be"
INPUTS = {
    "Repeated41TailOddMultiplier": (EVIDENCE, "lemmas", "4f32246556ca54069c84c7aef4a4f73da3d03c5e48ce62715cf93e55397ee70d"),
    "Repeated41TailRows": (EVIDENCE, "lemmas", "43c438a313915a3bb4c4a406a9d13c23c32132c64bb1e02643007b21dc7cf8b9"),
    "Repeated41TailPratt": (EVIDENCE, "lemmas", "36059d89e2b1076f3ddcb54ebcb4e13f21fcccdbdd55c7ceb727a0b258c4a5cc"),
    "Support53791CatalogueCore": (EVIDENCE, "lemmas", "150f6708a2b5a190ca170e1b98a6df8fa75576c67d5af6417e1b4d116e49393e"),
    "Catalogue53791Exclusion": (CATALOGUE, "research/erdos1052/prime41-53791-catalogue-d20f94", "98c44bf3cab44c199605cacd0877acef8c121245628be170c77f3aaf8ae6caff"),
    "Repeated41TailPrattRegistered": (EVIDENCE, "research/erdos1052/prime41-tail/candidates", "fd36c1415e75c7fefc0b9ef938232316f1d8eaa6f8bebd688c9ea4a171132eb2"),
}
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("repo", type=Path, help="math-work checkout containing both pinned commits")
parser.add_argument("build", type=Path, help="empty output directory")
parser.add_argument("--with-mathlib", action="store_true", help="also check the unconditional theorem using a configured pinned Mathlib environment")
parser.add_argument("--grouped", action="store_true", help="compile the 20 complete groups as separate modules")
args = parser.parse_args()
here = Path(__file__).resolve().parent
build = args.build.resolve()
build.mkdir(parents=True, exist_ok=True)
if any(build.iterdir()):
    parser.error("output directory must be empty")
lean = shutil.which("lean")
checker = shutil.which("leanchecker")
if not lean or not checker:
    parser.error("the matching lean and leanchecker must be on PATH")
version = subprocess.check_output([lean, "--version"], text=True).strip()
if PIN not in version or "version 4.33.1," not in version:
    parser.error("Lean 4.33.1 at the pinned commit is required")
env = dict(os.environ, LEAN_PATH=os.pathsep.join(filter(None,[str(build),os.environ.get("LEAN_PATH")])),
           LEAN_NUM_THREADS="1", MALLOC_ARENA_MAX="1")
source_manifest = json.loads((here/"pratt-inputs.json").read_text())
sha = lambda data: hashlib.sha256(data).hexdigest()
mods = []
for name, (commit, folder, expected) in INPUTS.items():
    if name.endswith("Registered") and not args.with_mathlib:
        continue
    raw = subprocess.check_output(["git", "-C", str(args.repo), "show", f"{commit}:{folder}/{name}.lean"])
    if sha(raw) != expected:
        raise ValueError("source digest differs: " + name)
    (build/(name+".lean")).write_bytes(raw)
    mods.append(name)
for name, key in [("Catalogue53791Pratt","pratt_source_sha256"),("Catalogue53791Primes","registered_source_sha256")]:
    if name.endswith("Primes") and not args.with_mathlib:
        continue
    raw = (here/(name+".lean")).read_bytes()
    if sha(raw) != source_manifest[key]:
        raise ValueError("generated digest differs: " + name)
    (build/(name+".lean")).write_bytes(raw)
    if name.endswith("Pratt") and args.grouped:
        subprocess.run([sys.executable, str(here/"shard_pratt.py"),str(here/(name+".lean")),str(build)],check=True)
        mods += ["Catalogue53791PrattTools", *[f"Catalogue53791PrattGroup{i}" for i in range(len(source_manifest["group_nodes"]))]]
    mods.append(name)
report = {"compiler":version,"grouped":args.grouped,"modules":{}}
for name in mods:
    src = build/(name+".lean")
    obj = build/(name+".olean")
    row = report["modules"][name] = {"source_sha256":sha(src.read_bytes())}
    for role, cmd in [("compile",[lean,"--root=.","-j1","-DElab.async=false","-DwarningAsError=true","-o",obj.name,src.name]),
                      ("independent_checker",[checker,name])]:
        t = time.monotonic()
        p = subprocess.run(cmd,cwd=build,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        row[role] = {"exit":p.returncode,"elapsed_seconds":round(time.monotonic()-t,3),"log_sha256":sha(p.stdout),"log":p.stdout.decode()}
        if role == "compile" and p.returncode == 0:
            row["object_sha256"] = sha(obj.read_bytes())
        (build/"receipt.json").write_text(json.dumps(report,indent=2)+"\n")
        print(name,role,p.returncode,flush=True)
        if p.returncode:
            raise SystemExit(p.returncode)
