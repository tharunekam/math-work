import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

source = os.environ["SOURCE_PIN"]
assert subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip() == source
folder = Path(__file__).resolve().parent
root_index = int(sys.argv[1])
candidate = json.loads((folder / "pari-candidates.json").read_text())[root_index]
m = int(candidate["root"])
roots = []
for file in folder.glob("explicit-triple-roots-*.json"):
    roots.extend(json.loads(file.read_text())["found"])
root = next(row for row in roots if int(row["m"]) == m)
out = Path("result")
out.mkdir(exist_ok=True)
validation = """
const fs=require('node:fs'),args=JSON.parse(fs.readFileSync(0,'utf8'));
const {verifyLargeTriple}=require(args.file);
const r=verifyLargeTriple(args.root,{m:args.root.m,witnesses:[],certificates:[]});
console.log(JSON.stringify(r));
"""
screen = subprocess.run(["node", "-e", validation], input=json.dumps({"root":root,"file":str(folder/"independent.cjs")}), text=True, capture_output=True, check=True)
direct = json.loads(screen.stdout)
def fib(i):
    a, b = 0, 1
    for _ in range(i):
        a, b = b, a+b
    return a

data = {"source":source, "root":str(m), "direct_all_indices":direct, "certificates":[], "pari":subprocess.run(["gp","--version"],text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,check=True).stdout.strip()}
used = [set(),set(),set()]
for number, row in enumerate(candidate["candidates"]):
    p, h, i, j = int(row["p"]), row["h"], row["i"], row["j"]
    assert h in (3,11,27) and i>1 and j>1 and (fib(i)%2 or fib(j)%2)
    assert p%2 and p + fib(i) + fib(j)**2 == m*m+h
    for s,v in zip(used,[p,i,j]):
        assert v not in s
        s.add(v)
    cf = out / f"gp-{root_index}-{number}.cert"
    command = f'c=primecert({p});if(type(c)=="t_INT" && c==0,error("composite"));if(!primecertisvalid(c),error("invalid"));write("{cf}",c);print("VERIFIED");quit\n'
    run = subprocess.run(["gp","-fq","-s","512M"], input=command,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=3600)
    assert run.returncode==0 and "VERIFIED" in run.stdout and cf.is_file(),run.stdout
    replay=f'c=read("{cf}");if(!primecertisvalid(c),error("invalid reread"));print("REPLAY_OK");quit\n'
    fresh=subprocess.run(["gp","-fq","-s","512M"],input=replay,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=600)
    assert fresh.returncode==0 and "REPLAY_OK" in fresh.stdout,fresh.stdout
    receipt={**row,"file":cf.name,"sha256":hashlib.sha256(cf.read_bytes()).hexdigest(),"source_stdout":run.stdout.strip(),"replay_stdout":fresh.stdout.strip(),"exit":0}
    data["certificates"].append(receipt)
    (out / f"receipt-{root_index}.json").write_text(json.dumps(data,indent=2)+"\n")
    print(f"VERIFIED_ECPP root={m} h={h} prime={p} indices={i},{j} sha256={receipt['sha256']}",flush=True)
assert sorted(row["h"] for row in data["certificates"])==[3]*3+[11]*3+[27]*3
print("THREE_COMPLETE",m,"roots and all Fibonacci axes and all pairwise prime intersections checked",flush=True)
