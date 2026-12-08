"""Check new prime certificates and join their exact original indices to the fourth-shell baseline."""
from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from importlib.util import spec_from_file_location,module_from_spec
def read(p):return json.loads(p.read_bytes())
p=ArgumentParser(description=__doc__)
for k in ["source","cert_dir","baseline","baseline_receipt","receipt","binary","gp","pari_data"]:
    p.add_argument(k,type=Path)
a=p.parse_args();d=a.source
ss=spec_from_file_location("curves",d/"certify-competing-residuals.py");curves=module_from_spec(ss);ss.loader.exec_module(curves)
src=next(x for x in read(d/"proth-simultaneous.json") if x["B"]==128);m=int(src["m"]);sq=m*m
assert m==int(src["k"])*2**src["a"]+1 and 0<int(src["k"])<2**src["a"] and pow(src["w"],(m-1)//2,m)==m-1
base=read(a.baseline_receipt)
assert base["root"]==str(m) and base["coverage"]==1943 and base["domain"]==902023 and base["fixed_37_all_covered"]
assert sha256(a.baseline.read_bytes()).hexdigest()==base["allocated_witness_digest"]
known={int(line.split(",")[0]) for line in a.baseline.read_text().splitlines()};assert len(known)==1943
p0={int(t["prime"]) for t in base["input_blocks"]};assert len(p0)==21
files=sorted(a.cert_dir.glob("squared-*.json"));rows=[read(file) for file in files]
assert files and len(rows)==len({t["prime"] for t in rows})
f=[0,1]
while f[-1]<=sq:f.append(f[-1]+f[-2])
def gp_text(x):
    if isinstance(x,list):return "["+",".join(map(gp_text,x))+"]"
    assert isinstance(x,str) and str(int(x))==x
    return x
new_winners={};proofs=[];total_ops=0;steps_count=0
for file,row in zip(files,rows):
    idx,k,prime,D=row["index"],row["alternative"],int(row["prime"]),int(row["displacement"])
    assert prime not in p0 and f[k]**2-f[idx]**2==D and D and prime==sq-D and min(idx,k)>=2
    assert f[k]%2==f[idx]%2 and prime%2 and prime>=3
    steps=row["raw_PARIGP_steps"];assert int(steps[0][0])==prime
    command=[str(a.gp.resolve()),"-fq","-s","64M","-D","datadir="+str(a.pari_data.resolve())]
    r=subprocess.run(command,input=("print(primecertisvalid("+gp_text(steps)+"))\nquit\n").encode(),capture_output=True,check=True)
    assert r.stdout==b"1\n" and not r.stderr
    payload=[];current=prime;chain=[]
    for n,tr,s,b,(xx,yy) in steps:
        n,tr,s=map(int,(n,tr,s));assert n==current and s>0 and (n+1-tr)%s==0
        current=(n+1-tr)//s;chain.append((n,current))
        payload.append(" ".join(map(str,["R",n,tr,s,b,xx,yy])))
    lucas={};curves.make_lucas(current,lucas);curves.verify_lucas(current,lucas)
    r=subprocess.run([str(a.binary.resolve())],input=("\n".join(payload)+"\n").encode(),capture_output=True,check=True)
    vals=r.stdout.splitlines();assert len(vals)==len(chain) and not r.stderr
    ops=0
    for line,expected in zip(vals,chain):
        z=line.split();assert len(z)==7 and (int(z[0]),int(z[1]))==expected;ops+=int(z[-1])
    designated=0
    for i in range(2,len(f)):
        u=f[i]+f[idx]**2
        if u>2*m:break
        if not(f[i]%2 or f[idx]%2):continue
        n=sq+u
        assert (f[i]%2 or f[k]%2) and n==prime+f[i]+f[k]**2 and sq<n<(m+1)**2 and n>450
        designated+=1;new_winners.setdefault(u,(i,idx,k,prime))
    assert designated==row["eligible_given_indices"]
    total_ops+=ops;steps_count+=len(vals)
    proofs.append({"source":file.name,"sha256":sha256(file.read_bytes()).hexdigest(),"given_squared_index":idx,"alternative_squared_index":k,"links":len(vals),"affine_operations":ops,"designated_pairs":designated})
w=sha256()
for u,(i,j,k,prime) in sorted(new_winners.items()):w.update(f"{u},{i},{j},{k},{prime}\n".encode())
unique=len(known|new_winners.keys())
out={"root":str(m),"entire_eligible_domain":902023,"baseline_primes":21,"baseline_inputs":len(known),"additional_certified_primes":len(proofs),
     "all_certified_primes":21+len(proofs),"new_axis_inputs_including_overlap":len(new_winners),"baseline_overlap":len(known & new_winners.keys()),
     "total_distinct_proved_inputs":unique,"additional_links":steps_count,"additional_affine_operations":total_ops,
     "direct_witness_sha256":w.hexdigest(),"baseline_witness_sha256":base["allocated_witness_digest"],"proofs":proofs,"exit":0}
a.receipt.write_text(json.dumps(out,indent=2)+"\n")
print("verified",len(proofs),"new primes;",unique,"distinct eligible original inputs;",steps_count,"new elliptic links;",total_ops,"new affine operations",flush=True)
