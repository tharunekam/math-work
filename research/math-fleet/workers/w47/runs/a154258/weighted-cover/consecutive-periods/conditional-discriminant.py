"""Bound every prime's cell peak via exact discriminants over composite moduli."""
import argparse
from collections import Counter
from math import gcd
from pathlib import Path
import json
import random
import subprocess

parser=argparse.ArgumentParser()
parser.add_argument("input",type=Path)
parser.add_argument("executable",type=Path)
parser.add_argument("start",type=int)
parser.add_argument("output",type=Path)
args=parser.parse_args()
exe=str(args.executable.resolve())

def split(m, roots):
    text=str(len(roots))+"\n"+"\n".join(map(str,roots))+"\n"
    ret=subprocess.run([exe,str(m)],input=text,text=True,capture_output=True,check=True)
    d=int(ret.stdout)
    if d!=1 and not (1<d<m and m%d==0): raise ValueError("invalid proper divisor")
    return d

rng=random.Random(154258)
for m in [35,121,1009,101*103*107]:
    for n in [1,5,10,25]:
        roots=sorted(rng.sample(range(m),n))
        unit=all(gcd(a-b,m)==1 for j,a in enumerate(roots) for b in roots[:j])
        assert (split(m,roots)==1)==unit
assert split(35,[0,5,7]) in [5,7]

def partition(m, points):
    freq=Counter(v%m for v in points)
    d=split(m,sorted(freq))
    if d==1: return [[str(m),max(freq.values()),len(freq)]]
    return partition(d,points)+partition(m//d,points)

records=[]
rows=json.loads(args.input.read_text())
for row in rows:
    if row["T"] not in [3750,7500]: continue
    m=int(row["rem"])
    f=[0,1]
    for k in range(2,7502): f.append((f[-1]+f[-2])%m)
    assert (f[7500],f[7501])==(0,1)
    for a in range(args.start,args.start+3):
        xs=[f[2*a+60*i] for i in range(125)]
        for b in range(30):
            ys=[pow(f[2*b+60*j],2,m) for j in range(125)]
            points=[(x+y)%m for x in xs for y in ys]
            parts=partition(m,points)
            record={"T":row["T"],"a":a,"b":b,"parts":parts,
                    "maxAcrossPrimeDivisors":max(z[1] for z in parts)}
            records.append(record)
        print(f"T={row['T']} ordinary={a} exact cells={len(records)}",flush=True)
assert len(records)==180
args.output.write_text(json.dumps(records,separators=(",",":"))+"\n")
print("records="+json.dumps(records,separators=(",",":")),flush=True)
