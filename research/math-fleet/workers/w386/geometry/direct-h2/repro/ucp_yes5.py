"""Enumerate all anchor-compatible negative five-set witnesses, then run deterministic unit propagation in the actual H2 clauses."""
from pathlib import Path
from itertools import combinations
from collections import Counter
import hashlib,json,subprocess
from h2_yes5 import Q
from central_search import formula,SPLIT
u,v,rows,raw=formula(SPLIT,2);ix={v:i for i,v in enumerate(v,1)};assert len(rows)==35750
with (Q/'witnesses.txt').open('w') as f:
 for p in combinations(range(16),5):
  if any(a in p and b in p and c in p and s for a,b,c,s in u):continue
  tag=''.join('0123456789abcdef'[i] for i in p);print(tag,*[-ix['color',*q] for q in combinations(p,3)],file=f)
(Q/'base.cnf').write_bytes(raw)
src=Q/'unit_witnesses.cpp';exe=Q/'unit_witnesses';subprocess.run(['g++','-O3','-std=c++17',str(src),'-o',str(exe)],check=True)
with (Q/'ucp.txt').open('w') as f:subprocess.run([str(exe),str(Q/'base.cnf'),str(Q/'witnesses.txt')],stdout=f,check=True)
a=[(s,int(c),int(n),int(k)) for s,c,n,k in (z.split() for z in (Q/'ucp.txt').read_text().splitlines())]
assert len(a)==4146;live=[r for r in a if r[1]<0];rec={'native_ucp_only':True,'eligible':len(a),'immediate_refutations':len(a)-len(live),'remaining':len(live),'remaining_units_minmax':[min((r[2] for r in live),default=None),max((r[2] for r in live),default=None)],'distributions':dict(Counter(r[0][0]+r[0][-1] for r in live)),'verified_source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),'cnf_sha256':hashlib.sha256(raw).hexdigest(),'output_sha256':hashlib.sha256((Q/'ucp.txt').read_bytes()).hexdigest()};(Q/'ucp.json').write_text(json.dumps(rec,indent=2)+'\n');print(rec['eligible'],rec['immediate_refutations'],rec['remaining'],rec['remaining_units_minmax'])

