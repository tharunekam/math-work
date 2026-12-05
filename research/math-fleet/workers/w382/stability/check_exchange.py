"""Compile the finite exchange proof and audit its exact declarations."""
import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

HERE=Path(__file__).resolve().parent
COMPILER="819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
PRIOR="ea256c557a19175ef7970286c71faa34f7479641"
ALLOWED={"propext","Quot.sound","Classical.choice"}


def checker(build,prior,last):
    env={**os.environ,"LEAN_PATH":os.pathsep.join([str(build)]+[str(Path(p).resolve()) for p in
           os.environ["LEAN_PATH"].split(os.pathsep) if p])}
    def run(args,tag):
        (build/(tag+".command")).write_text(" ".join(args)+"\n")
        log=build/(tag+".log")
        with log.open("w") as f:
            proc=subprocess.run(args,cwd=build,env=env,stdout=f,stderr=subprocess.STDOUT)
        if proc.returncode or re.search(r"\b(?:warning|error):",log.read_text()):
            raise RuntimeError(f"{tag} exited {proc.returncode}\n{log.read_text()[-6000:]}")
        return log.read_text()
    def compile(name):
        data=(build/(name+".lean")).read_bytes()
        assert not re.search(rb"\b(?:sorry|admit|sorryAx|native_decide|implemented_by)\b|^\s*axiom\s",data,re.M)
        run(["lean","-DwarningAsError=true","-j1","-o",name+".olean",name+".lean"],name)
        assert (build/(name+".olean")).stat().st_size>0
    version=run(["lean","--version"],"version").strip()
    assert COMPILER in version and "4.33.1" in version
    base=[("CanonicalBridge",HERE.parent/"extrema"/"CanonicalBridge.lean",None),
          ("SharpWitness90",prior/"SharpWitness90.lean","f110a93cb3f9a6164939c5f79bfbc6b514493079"),
          ("SharpWitness90Finset",prior/"SharpWitness90Finset.lean","53e1323c3460c173e070284743c98ca2443a26dd"),
          ("WindowPacking",HERE/"WindowPacking.lean",None),("WitnessCover",HERE/"WitnessCover.lean",None)]
    for name,source,expected in base:
        data=source.read_bytes()
        if expected:
            assert hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()==expected
        shutil.copyfile(source,build/(name+".lean"))
        compile(name)
    decls=[]
    exports=[]
    for k in range(last+1 if last != 33 else 0):
        plan=json.loads((build/f"plan-{k}.json").read_bytes())
        pages=[n for n in plan["order"] if "Clauses" in n]
        with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
            list(pool.map(compile,pages))
        for name in plan["order"]:
            if name not in pages: compile(name)
        exports.append(plan["root_module"])
        decls.append(plan["root"])
        print(f"Checked radius {k}, {plan['used_geometric_clauses']} distinct original obstructions.",flush=True)
        if k==2:
            shutil.copyfile(HERE/"WitnessIsolation.lean",build/"WitnessIsolation.lean")
            compile("WitnessIsolation")
            exports.append("WitnessIsolation")
            decls+=["Erdos142Interval90.Stability."+n for n in ["isolated_two","alternative_free","nearest_other"]]
        if k==6:
            shutil.copyfile(HERE/"WitnessRadiusSix.lean",build/"WitnessRadiusSix.lean")
            compile("WitnessRadiusSix")
            exports.append("WitnessRadiusSix")
            decls+=["Erdos142Interval90.Stability.radius_six","Erdos142Interval90.Stability.overlap34"]
    if last==33:
        for module in json.loads((build/"outside-plan.json").read_bytes()):
            compile(module)
        shutil.copyfile(HERE/"OutsideWitness.lean",build/"OutsideWitness.lean")
        compile("OutsideWitness")
        exports.append("OutsideWitness")
        decls+=["Erdos142Interval90.Stability."+n for n in ("omitted_seventeen","outside_le33","exact_complement")]
    audit="".join("import "+n+"\n" for n in exports)+"".join("#print axioms "+n+"\n" for n in decls)
    (build/"StabilityAudit.lean").write_text(audit)
    raw=run(["lean","--json","StabilityAudit.lean"],"StabilityAudit")
    axioms={}
    for line in raw.splitlines():
        msg=json.loads(line)
        assert msg["severity"]=="information"
        m=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",msg["data"].strip())
        assert m and m[1] not in axioms
        axioms[m[1]]=sorted(x.strip() for x in (m[2] or "").split(",") if x.strip())
        assert set(axioms[m[1]])<=ALLOWED
    assert set(axioms)==set(decls)
    hashes={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(build.glob("*.lean"))}
    receipt=dict(source=os.environ["GITHUB_SHA"],prior=PRIOR,version=version,through=last,
                 axioms=axioms,source_sha256=hashes,exit_status=0)
    (build/"stability.receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print(json.dumps({k:v for k,v in receipt.items() if k!="source_sha256"},indent=2),flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("prior",type=Path)
    p.add_argument("build",type=Path)
    p.add_argument("last",type=int,choices=[2,3,4,5,6,33])
    args=p.parse_args()
    checker(args.build.resolve(),args.prior.resolve(),args.last)
