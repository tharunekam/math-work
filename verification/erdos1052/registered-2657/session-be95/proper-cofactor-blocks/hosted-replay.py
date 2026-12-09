"""Check the recovered cofactor sources with the pinned Linux Lean release."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import time

base = Path("verification/erdos1052").resolve()
session = base / "coprime-cofactors/session-be95"
joint = session / "joint"
blocks = base / "registered-2657/session-be95/proper-cofactor-blocks"
sequence = base / "infinite-disjoint-prime-obstructions"
stage = Path(sys.argv[1]).resolve()
stage.mkdir(parents=True, exist_ok=True)
objects = stage / "objects"
env = dict(os.environ, LEAN_NUM_THREADS="1", MALLOC_ARENA_MAX="1")
records = {"commit": env.get("GITHUB_SHA"), "checks": [], "sources": {}, "named_axioms": {}}

def digest(data):
    return hashlib.sha256(data).hexdigest()

def save():
    (stage / "receipt.json").write_text(json.dumps(records, indent=2) + "\n")

def run(argv):
    start = time.monotonic()
    proc = subprocess.run(argv, cwd=stage, env=env, capture_output=True, encoding="utf-8")
    records["checks"].append(dict(command=argv, exit=proc.returncode, stdout=proc.stdout,
                                  stderr=proc.stderr, seconds=round(time.monotonic()-start, 3)))
    save()
    print(" ".join(argv), "exit", proc.returncode, flush=True)
    if proc.stdout or proc.stderr:
        print(proc.stdout, proc.stderr, flush=True)
    proc.check_returncode()
    return proc.stdout.strip()

def archive(path, expected):
    if digest(path.read_bytes()) != expected:
        raise ValueError("Source or object archive changed: " + str(path))
    return tarfile.open(path)

def copy_source(bundle, name, prefix=None):
    matches = [v for v in bundle.getmembers() if v.isfile() and Path(v.name).name == name]
    if prefix:
        matches = [v for v in matches if v.name.removeprefix("./") == prefix + "/" + name]
    data = {bundle.extractfile(v).read() for v in matches}
    if len(data) != 1:
        raise ValueError("Missing or ambiguous source: " + name)
    (stage / name).write_bytes(data.pop())

if "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in run(["lean", "--version"]):
    raise ValueError("Unexpected Lean version")

with archive(session/"binary-private/private-native-objects.tar.gz",
             "4166be3b62f4af42b0e71b015332c73e71c47e7ef58bbfe7c1c02e8956f98f4d") as tar:
    items = tar.getmembers()
    if len(items) != 290 or any(not m.isfile() or Path(m.name).parts != ("objects",Path(m.name).name) for m in items):
        raise ValueError("Unexpected native object archive layout")
    tar.extractall(stage, filter="data")

official = Path(run(["lean", "--print-prefix"])) / "lib/lean"
env["LEAN_PATH"] = os.pathsep.join(map(str, (stage, objects, official)))
assets = {}
def index(root):
    for p in root.rglob("*.olean"):
        name = ".".join(p.relative_to(root).with_suffix("").parts)
        stem = str(p.with_suffix(""))
        assets[name] = [[str(p)], [stem + ".ir.sig", stem + ".ir"]]
index(official)
index(objects)

def compile_module(name):
    src = stage / (name + ".lean")
    records["sources"][name] = digest(src.read_bytes())
    setup = stage / (name + ".setup.json")
    setup.write_text(json.dumps(dict(name=name,isModule=True,importArts=assets,
                                    dynlibs=[],plugins=[],options={})))
    out = run(["lean","-j1","--setup="+str(setup),"-DElab.async=false","-DwarningAsError=true",
               "-o",name+".olean",name+".lean"])
    stem = str(stage / name)
    assets[name] = [[stem+".olean"],[stem+".ir.sig",stem+".ir"]]
    run(["leanchecker","--verbose",name])
    for line in out.splitlines():
        if "depends on axioms:" in line:
            label, listed = line.split(" depends on axioms: ", 1)
            axioms = set(listed.strip("[]").split(", "))
            if axioms - {"propext","Classical.choice","Quot.sound"}:
                raise ValueError(line)
            records["named_axioms"][label.strip("'")] = sorted(axioms)
    save()

with archive(session/"uniform53-canonical-full-private.tar.gz",
             "b6a633b6cf84621d840d60f41c9b56d6e077bfba3abd83b2944c9a8dcbbf348a") as tar:
    for n in ["ArithmeticSplit1", "ArithmeticSplit2", "ArithmeticSplit3", "ArithmeticSplit4",
              "CanonicalUniformArithmetic"]:
        copy_source(tar, n+".lean", "native")
        compile_module(n)
if "PrimeSeedAffine" not in assets:
    with archive(session/"cofactor-prime-divisors.tar.gz",
                 "4f06ed170db2b4f5044d326b059ecb9cf2a276eb768e20a2c7f9222e223d6897") as tar:
        copy_source(tar, "PrimeSeedAffine.lean", "stock")
    compile_module("PrimeSeedAffine")

for folder, names in [(joint, ["BinarySeedSize","BoundedRepeatedPrime"]),
                      (blocks, ["BinaryHalfParity","IntervalForms","RecurrentCofactorBlocks",
                                "FiniteSieveArithmetic","FiniteSieveSurvivors"]),
                      (sequence, ["InfiniteCoprimeSelection","InfiniteBinaryObstructions",
                                  "DisjointPrimeObstructions","InfiniteBinaryAudit","DisjointPrimeAudit"])]:
    for name in names:
        shutil.copyfile(folder/(name+".lean"), stage/(name+".lean"))
        compile_module(name)
required = {"UniformBinary.bounded_wait_cofactor_blocks","Residual2657.prime_survivors",
            "UniformBinary.infinite_disjoint_prime_obstructions"}
if not required.issubset(records["named_axioms"]):
    raise ValueError("Missing named axiom reports: "+str(required-set(records["named_axioms"])))
