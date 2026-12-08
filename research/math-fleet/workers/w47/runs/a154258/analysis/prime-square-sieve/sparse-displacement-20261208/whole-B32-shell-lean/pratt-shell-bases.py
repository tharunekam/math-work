"""Convert the complete 74-digit shell to elementary ECPP prefixes and exact Pratt leaves."""
import argparse
import ast
from hashlib import sha256
import json
from math import isqrt,prod
from pathlib import Path
import subprocess

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("certificates",type=Path);parser.add_argument("output",type=Path);parser.add_argument("--gp",required=True,type=Path)
args=parser.parse_args()
files=sorted(args.certificates.glob("block-*.json"))
assert len(files)==90
roots={};lengths={};nodes={};pending=set();cutoff=10000
for file in files:
    for r in json.loads(file.read_bytes()):
        i=r["index"];n=int(r["prime"]);p=n;count=0
        for row in r["steps"]:
            cur,t,s=map(int,row[:3]);assert cur==p and s>0 and (cur+1-t)%s==0
            q=(cur+1-t)//s
            if (q-1)**2<=4*cur:break
            p=q;count+=1
        assert i not in roots
        roots[i]={"index":i,"prime":str(n),"pratt_base":str(p),"retained_elliptic_links":count,"pari_links":len(r["steps"]),"block":file.name}
        pending.add(p)
assert sorted(roots)==list(range(1433))
def factor_layer(subjects):
    code=''.join(f'c=factor({p-1});print("{p} ",Vec(c[,1])," | ",Vec(c[,2]));\n' for p in subjects)+'quit\n'
    result=subprocess.run([str(args.gp.resolve()),"-fq","-s","32M","-D","parisizemax=256M"],input=code.encode(),capture_output=True,check=True,timeout=3600)
    data={}
    for line in result.stdout.decode().splitlines():
        name,rest=line.split(" ",1);f,e=rest.split(" | ");p=int(name)
        fs=ast.literal_eval(f);es=ast.literal_eval(e)
        assert len(fs)==len(es) and len(set(fs))==len(fs) and all(2<=q<p for q in fs) and all(s>0 for s in es)
        assert prod(q**s for q,s in zip(fs,es))==p-1
        data[p]=list(zip(fs,es))
    if set(data)!=set(subjects):raise ValueError((len(data),len(subjects),result.stderr[-250:]))
    return data
while pending:
    layer=sorted(pending-set(nodes));pending=set()
    for small in [p for p in layer if p<=cutoff]:
        assert small>=2 and all(small%d for d in range(2,isqrt(small)+1))
        nodes[small]={"trial":True}
    large=[p for p in layer if p>cutoff]
    for k in range(0,len(large),120):
        vals=factor_layer(large[k:k+120])
        for p,fac in vals.items():
            a=next(a for a in range(2,p) if pow(a,p-1,p)==1 and all(pow(a,(p-1)//q,p)!=1 for q,e in fac))
            nodes[p]={"primitive":str(a),"factorization":[[str(q),e] for q,e in fac]}
            pending.update(q for q,e in fac if q not in nodes)
        print("checked",len(nodes),"Pratt nodes; current layer",k+len(vals),"/",len(large),flush=True)
for p,row in sorted(nodes.items()):
    if "trial" in row:continue
    a=int(row["primitive"]);fac=[(int(q),v) for q,v in row["factorization"]]
    assert all(q in nodes and q<p for q,e in fac) and prod(q**e for q,e in fac)==p-1
    assert pow(a,p-1,p)==1 and all(pow(a,(p-1)//q,p)!=1 for q,e in fac)
record={"cutoff":cutoff,"original_residuals":len(roots),"elementary_elliptic_links":sum(z["retained_elliptic_links"] for z in roots.values()),
        "full_pari_links":sum(z["pari_links"] for z in roots.values()),"distinct_pratt_bases":len({z["pratt_base"] for z in roots.values()}),"total_pratt_nodes":len(nodes),
        "largest_pratt_base":str(max(int(z["pratt_base"]) for z in roots.values())),"input_hashes":{p.name:sha256(p.read_bytes()).hexdigest() for p in files},
        "roots":[roots[i] for i in sorted(roots)],"nodes":{str(p):n for p,n in sorted(nodes.items())},"exit":0}
args.output.write_text(json.dumps(record,separators=(",",":"))+"\n")
print("COMPLETE",record["original_residuals"],record["elementary_elliptic_links"],len(nodes),record["largest_pratt_base"],sha256(args.output.read_bytes()).hexdigest(),flush=True)
