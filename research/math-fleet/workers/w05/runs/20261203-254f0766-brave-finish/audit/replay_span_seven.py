"""Verify the finite rows and rational travel bound for normalized span seven."""
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
from itertools import combinations
from math import comb
import json
import re
import subprocess

root=Path(__file__).resolve().parents[1]
here=Path(__file__).resolve().parent
basis=root/'resume-basis'
if not basis.is_dir():
    basis=root/'coin/resume-basis'
src=basis/'height3_positions.cpp'
rows_src=basis/'height3_search_rows.json'
rows=[row for row in json.loads(rows_src.read_bytes()) if 7<=row[0]<=16]
assert [row[0] for row in rows]==list(range(7,17))
records=[]
source_bytes=src.read_bytes()
with TemporaryDirectory() as temp:
    exe=Path(temp)/'finite-cover'
    snapshot=Path(temp)/'height3_positions.cpp'
    snapshot.write_bytes(source_bytes)
    subprocess.run(['g++','-std=c++20','-O3',str(snapshot),'-o',str(exe)],check=True)
    for s,w,nodes in rows:
        args=[str(exe),str(s),str(w),'3',str(nodes),'1']
        result=subprocess.run(args,check=True,text=True,capture_output=True)
        match=re.fullmatch(r's=(\d+) W=(\d+) feasible=(\d+) nodes=(\d+) ms=(\d+)\n',result.stdout)
        assert match
        sv,wv,feasible,nv,ms=map(int,match.groups())
        assert (sv,wv,feasible,nv)==(s,w,0,nodes)
        records.append(dict(s=s,width=w,nodes=nv,milliseconds=ms))
        print(s,w,nv,flush=True)
masks={sum(m) for k in range(3) for m in combinations([1<<i for i in range(9)],k)}
assert len(masks)==46 and all(73+x not in masks for x in masks)
def budget(s):
    m=2+s+1+comb(s+1,2)
    return 76+2*m*m
a=[budget(17+i) for i in range(5)]
tail=0
while a:
    tail+=a[0]
    a=[y-x for x,y in zip(a,a[1:])]
tail=Fraction(2*tail,2**17)
prefix=sum(Fraction(w+2,2**s) for s,w,nodes in rows)
available={u:Fraction(2*(128+u)-n,128) for u,n in [(73,201),(83,224),(85,224),(101,261),(107,256)]}
assert prefix+tail==Fraction(12541,8192)<min(available.values())==Fraction(197,128)
record=dict(status='independent finite replay of auxiliary paper implication',cppSHA256=sha256(source_bytes).hexdigest(),rows=records,finiteWidthCharge=str(prefix),polynomialTailCharge=str(tail),totalCharge=str(prefix+tail),availableCharge={str(k):str(v) for k,v in available.items()},rootSolved=False,checkedInLean=False)
(here/'span-seven-replay.json').write_text(json.dumps(record,indent=2)+'\n')
print(record['totalCharge'])
