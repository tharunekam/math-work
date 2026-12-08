import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys

proof = pathlib.Path("proof")
formal = pathlib.Path("formal")
root = proof / "research/math-fleet/workers/w47/runs/a154258/analysis/fibonacci-offset-collisions/global-extrema/axis-primes-in-original-shells/fixed-original-offset/periodic-screen/formal/"
out = pathlib.Path("compiled")
out.mkdir(exist_ok=True)
build = formal / ".lake/build/lib/lean"
build.mkdir(exist_ok=True,parents=True)
pin = os.environ["SOURCE_PIN"]
def output(path, args):
    return subprocess.check_output(args, cwd=path, text=True, stderr=subprocess.STDOUT).strip()
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
assert output(proof,["git","rev-parse","HEAD"])==pin
assert output(formal,["git","rev-parse","HEAD"])=="9097e2f90e66d2f6244209cb1c07f7120d17ec53"
assert output(formal/".lake/packages/mathlib",["git","rev-parse","HEAD"])=="0df444a360eaa60ab8c11dca51a86af692955474"
version=output(formal,["lean","--version"])
assert "4.33.1" in version
stage=sys.argv[1]
shard=int(sys.argv[2]) if len(sys.argv)>2 else -1
prior=set()
for receipt in pathlib.Path("prior").glob("*/receipt.json"):
    doc=json.loads(receipt.read_text())
    assert doc["source"]==pin and doc["version"]==version and doc["complete"],receipt
    for m in doc["checked"]:
        assert m["exit"]==0 and m["module"] not in prior and m["source_sha256"]==digest(root/(m["module"]+".lean")),m
        prior.add(m["module"])
        for fname,wanted in m["objects"].items():
            file=receipt.parent/fname
            assert file.name==fname and fname.startswith(m["module"]+".olean") and digest(file)==wanted
            shutil.copy2(file,build/fname)
commons=["AxisDoubling","SeedKernel","SeedBoundaries"]
chunks=["CertifiedAxisChunk"+str(i).zfill(2) for i in range(62)]
if stage=="foundation":
    assert not prior
    modules=commons
elif stage=="packet":
    assert prior==set(commons),prior
    modules=chunks[shard::8] if shard<8 else ["SeedPrimeSupport"]
else:
    assert stage=="aggregate" and prior==set(commons+chunks+["SeedPrimeSupport"]),prior
    modules=["CertifiedAxisSeed","OriginalAxisPrime"]
axes={"SeedKernel":["A154258.AxisDoubling.modularPair_correct","A154258.AxisDoubling.filtered_step"],
      "SeedPrimeSupport":["A154258.AxisDoubling.Seed.projection_ordinary","A154258.AxisDoubling.Seed.projection_square","A154258.AxisDoubling.Seed.true_gate_admits"],
      "CertifiedAxisSeed":["A154258.AxisDoubling.Seed.all_indices"],
      "OriginalAxisPrime":["A154258.AxisDoubling.Seed."+s for s in ["actual_index","ordinary_line_impossible","square_line_impossible","five_exceptions_impossible"]]}
report={"source":pin,"runner_commit":os.environ["GITHUB_SHA"],"version":version,"stage":stage,"shard":shard,"previous_modules":sorted(prior),"checked":[],"complete":False}
def save():
    (out/"receipt.json").write_text(json.dumps(report,indent=2))
save()
for module in modules:
    file=root/(module+".lean")
    assert not re.search(rb"\b(sorry|admit|axiom|native_decide)\b",file.read_bytes())
    shutil.copy2(file,formal/file.name)
    args=["lake","env","lean","-DwarningAsError=true","-o",f".lake/build/lib/lean/{module}.olean",file.name]
    proc=subprocess.run(args,cwd=formal,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    row={"module":module,"source_sha256":digest(file),"command":args,"exit":proc.returncode,"stdout":proc.stdout,"objects":{}}
    report["checked"].append(row)
    save()
    print(module,proc.returncode,proc.stdout,flush=True)
    if proc.returncode: sys.exit(proc.returncode)
    for name in axes.get(module,[]):
        lines=[line for line in proc.stdout.splitlines() if (name+"'") in line]
        assert len(lines)==1,lines
        if "does not depend on any axioms" not in lines[0]:
            match=re.search(r"depends on axioms:\s*\[([^\]]*)\]",lines[0])
            assert match and {s.strip() for s in match[1].split(",") if s.strip()}<={"propext","Classical.choice","Quot.sound"},lines
    assert (build/(module+".olean")).is_file()
    for obj in build.glob(module+".olean*"):
        if obj.is_file():
            shutil.copy2(obj,out/obj.name)
            row["objects"][obj.name]=digest(obj)
    save()
report["complete"]=True
save()
