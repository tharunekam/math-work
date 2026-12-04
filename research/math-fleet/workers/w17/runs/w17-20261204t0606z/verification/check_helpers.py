#!/usr/bin/env python3
"""Kernel-check research helper lemmas; this is not an official target acceptance."""
import hashlib, json, os, re, subprocess, sys
from pathlib import Path
evidence, formal, receipt = map(lambda s: Path(s).resolve(), sys.argv[1:])
receipt.mkdir(parents=True, exist_ok=True)
packet = "research/math-fleet/workers/w17/runs/w17-20261204t0606z"
source_path = packet + "/helpers/MaskComplement.lean"
names = ["complement_mass", "complement_feasible", "choose_complement", "sparse_mask_of_pair"]
def run(argv, cwd, label, timeout=1200):
    p = subprocess.run(argv, cwd=cwd, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=timeout)
    (receipt / (label + ".stdout.log")).write_text(p.stdout)
    (receipt / (label + ".stderr.log")).write_text(p.stderr)
    (receipt / (label + ".invocation.json")).write_text(json.dumps({"argv":argv,"cwd":str(cwd),"exit_code":p.returncode}, indent=2)+"\n")
    if p.returncode: print(p.stdout); print(p.stderr); raise RuntimeError(label + " failed with " + str(p.returncode))
    return p.stdout
outcome = {"target_verified":False,"helper_kernel_checked":False,"scope":"Four generic complementary-mask lemmas only","evidence_commit":os.environ.get("GITHUB_SHA")}
try:
    head=run(["git","rev-parse","HEAD"], evidence, "evidence-head").strip()
    if head != os.environ["GITHUB_SHA"]: raise ValueError("wrong evidence commit")
    if run(["git","rev-parse","HEAD"], formal,"formal-head").strip() != "9097e2f90e66d2f6244209cb1c07f7120d17ec53": raise ValueError("wrong formal pin")
    if (formal/"lean-toolchain").read_text().strip() != "leanprover/lean4:v4.33.1": raise ValueError("wrong Lean toolchain")
    manifest=(formal/"lake-manifest.json").read_bytes()
    if hashlib.sha256(manifest).hexdigest() != "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9": raise ValueError("wrong dependency manifest")
    source=(evidence/source_path).read_bytes()
    outcome["source_sha256"]=hashlib.sha256(source).hexdigest()
    (receipt/"MaskComplement.lean").write_bytes(source)
    if re.search(r"\b(sorry|admit|axiom|unsafe|partial|native_decide|sorryAx|implemented_by|extern|run_cmd|elab|macro|initialize)\b", source.decode()): raise ValueError("forbidden helper source token")
    run(["lake","exe","cache","get"], formal, "cache",1200)
    packages=json.loads(manifest)["packages"]
    for p in packages:
        folder=formal/".lake/packages"/p["name"]
        actual=subprocess.check_output(["git","rev-parse","HEAD"],cwd=folder,text=True).strip()
        if actual!=p["rev"]: raise ValueError("wrong package pin: "+p["name"])
        if subprocess.check_output(["git","diff","--name-only","HEAD","--"],cwd=folder,text=True).strip(): raise ValueError("modified package "+p["name"])
    version=run(["lean","--version"], formal,"lean-version",60).strip()
    if "4.33.1" not in version or "819816b2" not in version: raise ValueError("wrong compiler identity")
    outcome["lean_version"]=version
    guard="\n"+"\n".join("#print axioms MathFleetVegaMasks."+n for n in names)+"\n"
    staged=formal/"MathFleetVegaMaskCheck.lean"
    staged.write_bytes(source+guard.encode())
    log=run(["lake","env","lean",str(staged)],formal,"kernel",1800)
    print(log)
    allowed={"propext","Classical.choice","Quot.sound"}
    audit={}
    for n in names:
        name="MathFleetVegaMasks."+n
        plain="'"+name+"' does not depend on any axioms"
        m=re.search(re.escape("'"+name+"' depends on axioms: [")+r"([^\]]*)\]",log)
        if plain in log: axioms=[]
        elif m: axioms=[x.strip() for x in m.group(1).split(",") if x.strip()]
        else: raise ValueError("missing axiom report: "+name)
        if not set(axioms)<=allowed: raise ValueError("forbidden axiom in "+name)
        audit[name]=axioms
    if (evidence/source_path).read_bytes()!=source: raise ValueError("source mutated")
    outcome["axioms"]=audit
    outcome["helper_kernel_checked"]=True
except Exception as ex:
    outcome["error"]=str(ex)
finally:
    (receipt/"result.json").write_text(json.dumps(outcome,indent=2,sort_keys=True)+"\n")
    print("W17_HELPER_RECEIPT="+json.dumps(outcome,sort_keys=True))
sys.exit(0 if outcome["helper_kernel_checked"] else 1)
