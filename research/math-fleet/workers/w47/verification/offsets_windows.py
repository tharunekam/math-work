"""Independently replay the bounded-shift sources on the native Windows kernel."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(os.environ["GITHUB_WORKSPACE"])
FORMAL = ROOT / "formal"
RESULT = ROOT / "offset-results"
BUILD = ROOT / "offset-build"
DIR = Path("research/math-fleet/workers/w47/runs/a154258/shift-difference")
LOADER = Path("research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py")
INPUT = {
    "NearDifference": "61b49c52ccc886ded6e99a6630cf4feff9febd55",
    "GapRectangle98": "5c3f6a002ca81f9b4c54c49aa9a085c07e2a129a",
    "FiniteGap98": "275b5b3b7aabe6aee53c7452b7a961baa42a00c1",
    "GapWitnesses": "95ce1b28db3eed7638661a4160ca5b83d9b3234c",
    "LeastGap98": "dbe42d64a5f78640aa0d2ea97cc33a69312d11a3",
    "ModularDifference98": "826734a08aef198e243098c5ec89d1a33f80ccbf",
    "SharedRecurrence": "d9bdb728c066f07a9fa217b38d05e3dc53f8b580",
    "ProgressionLower": "ef620862e156af1f007c515b042fbf8aba30611e",
    "SparseDistances": "2a7754b5e1bcc78265683b1502ffb86135c4a027",
    "SparseGoodStep": "fac2f6d497ccc31e78d82ddbe97ed0063be594ec",
    "InfiniteOffsets": "7285509dda8a1ea84c456cf050e5e7c22868ecfa"
}
FORMAL_PIN = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
LEAN_PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MATHLIB_PIN = "0df444a360eaa60ab8c11dca51a86af692955474"
SOURCE_PIN = "df5de903ebeb8f4effd39625734fe6057ecb3155"
LOADER_PIN = "4242bf1879c6f38bc3a3e2f9ce9e295429f1c2cf"
LOADER_BLOB = "8c0b8fb00eb8392100d37c716d3695d96b1bbb6f"
EXPECTED = {
    "SparseDistances": ["dyadic_attained_bound", "bad_steps_bound", "no_shared_progression"],
    "SparseGoodStep": ["exists_universally_disjoint_step", "exists_disjoint_step_dyadic"],
    "SharedRecurrence": ["shared_summand_recurs", "shared_odd_prime_on_every_ray"],
    "ProgressionLower": ["short_attained_multiple", "disjoint_spacing_lower", "disjoint_offset_packing", "disjoint_offset_density_bound"],
    "InfiniteOffsets": ["infinite_universally_disjoint_offsets", "offsets_share_no_summand"],
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
IMPORTS = ["Mathlib.Data.Nat.Fib.Basic", "Mathlib.Tactic.Ring", "Mathlib.Algebra.Ring.Parity",
           "Mathlib.Data.Fintype.Pigeonhole", "Mathlib.Data.Nat.ModEq", "Mathlib.Data.Nat.Prime.Defs",
           "Mathlib.Data.Fintype.Prod", "Mathlib.Data.Finset.Card", "Mathlib.Data.Finset.Prod"]

def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def head(repo):
    return subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip()

def compile_sources(lean):
    BUILD.mkdir(exist_ok=True)
    env = {**os.environ, "LEAN_PATH": str(BUILD)+os.pathsep+os.environ.get("LEAN_PATH", "")}
    reports = []
    for name, expected_blob in INPUT.items():
        original = ROOT / "source" / DIR / (name+".lean")
        data = original.read_bytes()
        assert blob(data) == expected_blob, name
        target = BUILD / original.name
        shutil.copyfile(original, target)
        command = [str(lean), "-j1", "--root="+str(BUILD), "-o", str(BUILD/(name+".olean")),
                   "-DautoImplicit=false", str(target)]
        run = subprocess.run(command, env=env, cwd=FORMAL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (RESULT/(name+".log")).write_bytes(run.stdout)
        stdout = run.stdout.decode("utf-8", errors="replace")
        print(stdout, end="", flush=True)
        declarations = {}
        for line in stdout.splitlines():
            match = re.search(r"'([^']+)' depends on axioms: \[([^\]]*)\]",line)
            if match:
                declarations[match.group(1)] = [a.strip() for a in match.group(2).split(",") if a.strip()]
            match = re.search(r"'([^']+)' does not depend on any axioms",line)
            if match:
                declarations[match.group(1)] = []
        printed = {d.rsplit(".",1)[-1] for d in declarations}
        acceptable = (run.returncode == 0 and "warning:" not in stdout
                      and all(set(ax) <= ALLOWED for ax in declarations.values())
                      and set(EXPECTED.get(name,[])) <= printed)
        reports.append({"source":name,"git_blob":expected_blob,"source_sha256":hashlib.sha256(data).hexdigest(),
                        "command":command,"exit":run.returncode,"stdout_sha256":hashlib.sha256(run.stdout).hexdigest(),
                        "declarations":declarations,"accepted":acceptable})
        print(json.dumps(reports[-1],ensure_ascii=True),flush=True)
    receipt = {"source_commit":SOURCE_PIN,"lean_commit":LEAN_PIN,"mathlib_commit":MATHLIB_PIN,
               "formal_commit":FORMAL_PIN,"results":reports,"accepted":all(r["accepted"] for r in reports)}
    (RESULT/"receipt.json").write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf-8")
    return 0 if receipt["accepted"] else 1

def main():
    RESULT.mkdir(exist_ok=True)
    assert head(FORMAL) == FORMAL_PIN and head(ROOT/"source") == SOURCE_PIN
    assert head(ROOT/"loader") == LOADER_PIN
    script = ROOT/"loader"/LOADER
    assert blob(script.read_bytes()) == LOADER_BLOB
    spec = importlib.util.spec_from_file_location("pinned_windows_lean",script)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    module.TEMP.mkdir(parents=True,exist_ok=True)
    lean = module.toolchain()
    lake = lean.parent/"lake.exe"
    env = {**os.environ,"PATH":str(lean.parent)+os.pathsep+os.environ["PATH"]}
    version = subprocess.check_output([str(lean),"--version"],text=True).strip()
    print(version,flush=True)
    assert LEAN_PIN in version and "4.33.1" in version
    subprocess.run([str(lake),"exe","cache","get",*IMPORTS],cwd=FORMAL,env=env,check=True)
    assert head(FORMAL/".lake/packages/mathlib") == MATHLIB_PIN
    result = subprocess.run([str(lake),"env",sys.executable,"-X","utf8","-I",__file__,"--compile",str(lean)],
                            cwd=FORMAL,env=env)
    return result.returncode

if __name__ == "__main__":
    sys.exit(compile_sources(Path(sys.argv[2])) if len(sys.argv)>1 and sys.argv[1]=="--compile" else main())
