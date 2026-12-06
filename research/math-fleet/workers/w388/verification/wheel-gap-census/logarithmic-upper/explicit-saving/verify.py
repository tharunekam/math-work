"""Build the pinned donor import closure and audit every new public theorem."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

work = Path.cwd()
project = work / "openai" / "lean"
brunel = work / "brunel" / "research" / "erdos687"
fc = work / "formal" / "FormalConjectures"
sources = work / "worker" / "research/math-fleet/workers/w388/verification/wheel-gap-census/logarithmic-upper/explicit-saving/"
local = {"SharpSigned":work/"worker"/"research/math-fleet/workers/w388/verification/wheel-gap-census/logarithmic-upper/sharp-signed/SharpSigned.lean",
         "ReferenceRational":work/"numeric"/"research/math-fleet/workers/w388/verification/wheel-gap-census/logarithmic-upper/reference-rational/ReferenceRational.lean"}
out = work / "result"
private = work / "compile-w388"
out.mkdir(exist_ok=True)
private.mkdir(exist_ok=True)

def output(argv, cwd=work):
    return subprocess.check_output(argv, cwd=cwd, text=True).strip()

def hash_file(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def git_blob(path):
    data = path.read_bytes()
    return hashlib.sha1(f"blob {len(data)}\0".encode()+data).hexdigest()

def checked(argv, name, cwd=work, env=None):
    (out/(name+".command.json")).write_text(json.dumps(argv)+"\n")
    with (out/(name+".log")).open("wb") as stream:
        run = subprocess.run(argv,cwd=cwd,env=env,stdout=stream,stderr=subprocess.STDOUT)
    (out/(name+".exit")).write_text(str(run.returncode)+"\n")
    if run.returncode:
        with (out/(name+".log")).open() as stream:
            for line in stream: print(line.rstrip(),flush=True)
        raise SystemExit(run.returncode)

pins = {"openai":"fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb",
        "brunel":"12a9f5d8f7fd3a39b7e3fafe4c5c168491243bb2",
        "formal":"9097e2f90e66d2f6244209cb1c07f7120d17ec53",
        "worker":os.environ["GITHUB_SHA"]}
for directory,sha in pins.items():
    assert output(["git","rev-parse","HEAD"],work/directory)==sha
assert output(["git","rev-parse","HEAD"],project/".lake/packages/mathlib")=="d13f23b723b8a846827a245b89c10fc7d3f11612"
assert output(["git","rev-parse","HEAD"],work/"numeric") == "40b33a2dc8a809d571fa3f64ae9f91dba59b43ec"
assert git_blob(local["SharpSigned"]) == "a60efe87abc8459f00d011f0da433ef1c112849f"
assert git_blob(local["ReferenceRational"]) == "7e785b76a586757d82fe412f7d348f08bdf9f54b"
pins["accepted_signed_run"] = 47651020529
pins["accepted_reference_run"] = 47676288025
pins["numeric_worker"] = "40b33a2dc8a809d571fa3f64ae9f91dba59b43ec"
pins["lean"]=output(["lean","--version"])
assert "version 4.34.1," in pins["lean"]
(out/"pins.json").write_text(json.dumps(pins,indent=2)+"\n")

# Brunel assembles the catalog's four definitions literally in BorneNative687.
# Verify their complete source texts against the exact public FC commit.
native=(brunel/"BorneNative687.lean").read_text()
catalog={}
for fname,decl in [("GreensOpenProblems/46.lean","def IsCoveredByResidues "),
                   ("ErdosProblems/687.lean","noncomputable def Y "),
                   ("ErdosProblems/970.lean","def IsJacobsthalBound "),
                   ("ErdosProblems/970.lean","noncomputable def jacobsthalFunction ")]:
    text=(fc/fname).read_text()
    start=text.index(decl)
    definition=text[start:text.index("\n\n",start)].strip()
    assert native.count(definition)==1,decl
    catalog[decl.strip()]=hashlib.sha256(definition.encode()).hexdigest()
(out/"catalog-definitions.json").write_text(json.dumps(catalog,indent=2)+"\n")

# Compile every locally imported donor source exactly once and use Lake for the
# external OAI imports. Mathlib cache and all source bytes remain unmodified.
imports=re.compile(r"^\s*(?:public\s+)?import\s+([\w.«»]+)",re.MULTILINE)
visited=set()
active=set()
ordered=[]
external=set()
def visit(name,src):
    if name in visited: return
    if name in active: raise RuntimeError("import cycle: "+name)
    active.add(name)
    text=src.read_text()
    for dep in imports.findall(text):
        target=local.get(dep,brunel/(dep.replace(".","/")+".lean"))
        if target.is_file(): visit(dep,target)
        elif dep.startswith("OAI."): external.add(dep)
        elif dep.split(".")[0] not in {"Mathlib","Std","Init","Lean","Aesop","Batteries","Qq","Plausible"}:
            raise RuntimeError(f"missing import {dep} from {name}")
    active.remove(name)
    visited.add(name)
    ordered.append((name,src))

visit("ExplicitSaving",sources/"ExplicitSaving.lean")
(out/"closure.json").write_text(json.dumps({"external":sorted(external),"order":[
    {"name":name,"source_blob":git_blob(src),"sha256":hash_file(src)} for name,src in ordered]},indent=2)+"\n")
# The published aggregate carries these dependencies as exact Git patches.
# A plain Lake cache restore fetches the bases but does not run the post-update hook.
# Apply only the two native inputs used by the OAI Jacobsthal closure and verify byte-level reversal.
for package in ["PrimeNumberTheoremAnd","StrongPNT"]:
    pkg = project/".lake"/"packages"/package
    patch = project/"patches"/(package+"-lean4341.patch")
    args = ["git","apply","--reverse","--check",str(patch)]
    if subprocess.run(args,cwd=pkg,capture_output=True).returncode:
        checked(["git","apply","--check",str(patch)],package+"-forward-check",pkg)
        checked(["git","apply",str(patch)],package+"-apply",pkg)
    checked(args,package+"-reverse-check",pkg)
    pins[package] = {"base":output(["git","rev-parse","HEAD"],pkg),"patch_sha256":hash_file(patch)}
(out/"pins.json").write_text(json.dumps(pins,indent=2)+"\n")
checked(["lake","build",*sorted(external)],"OAI-dependencies",project)
lean_path=output(["lake","env","printenv","LEAN_PATH"],project)
env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(private),*[str((project/p).resolve()) for p in lean_path.split(os.pathsep)]]))
lean=shutil.which("lean")
for name,src in ordered:
    target=private/(name+".lean")
    shutil.copyfile(src,target)
    argv=[lean,"-j1","-DElab.async=false","--json","-o",name+".olean",name+".lean"]
    if name in {"SharpSigned","ReferenceRational","ExplicitSaving"}: argv.insert(3,"-DwarningAsError=true")
    print("Checking "+name,flush=True)
    checked(argv,name,private,env)
    with (out/"olean-sha256.txt").open("a") as stream:
        print(hash_file(private/(name+".olean")),name+".olean",file=stream)

expected={"W388ExplicitSaving.signed_157","W388ExplicitSaving.cutoff_2157"}
proofs={}
for line in (out/"ExplicitSaving.log").read_text().splitlines():
    d=json.loads(line)
    assert d["severity"]=="information",d
    msg=d["data"]
    m=re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",msg)
    if m: name,axs=m.groups(); values={a.strip() for a in axs.split(",") if a.strip()}
    else:
        m=re.fullmatch(r"'([^']+)' does not depend on any axioms",msg)
        assert m,msg
        name=m.group(1); values=set()
    assert name not in proofs and values<={"propext","Quot.sound","Classical.choice"},msg
    proofs[name]=sorted(values)
assert set(proofs)==expected,(set(proofs),expected)
for m,path in [*local.items(),("ExplicitSaving",sources/"ExplicitSaving.lean")]:
    shutil.copyfile(path,out/(m+".lean"))
(out/"strict-verdict.json").write_text(json.dumps(dict(status="ACCEPTED",pins=pins,
    canonical_definition_hashes=catalog,proofs=proofs),indent=2)+"\n")
print("ACCEPTED: both closed signed and cutoff estimates, exponent 157/1000",flush=True)
