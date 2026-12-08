import json,os,sys,collections
import sympy as sp
from pathlib import Path
x=sp.Symbol("x")
for h in (0,1):
 source=json.loads(Path(f"source{h}.json").read_text())
 facts={}
 keys=set()
 for r in source:
  key=",".join(r)
  if key in facts:continue
  f=sp.Poly.from_list(list(reversed(list(map(int,r)))),x,domain=sp.ZZ)
  coeff,fs=f.factor_list()
  row=[]
  for p,m in fs:
   n=tuple(map(int,reversed(p.all_coeffs())))
   row.append([n,m]);keys.add(n)
  facts[key]=row
 out=sorted([k for k in keys if len(k) in (3,4) and any(b[1]>0 for b,m in sp.polys.polytools.intervals(sp.Poly.from_list(list(reversed(k)),x),eps=sp.Rational(1,50)))])
 Path(f"heights{h}.json").write_text(json.dumps(out,separators=(",",":")))
 Path(f"factorization{h}.json").write_text(json.dumps(facts,separators=(",",":")))
 print(h,len(source),len(facts),len(keys),len(out),collections.Counter(len(k) for k in out),flush=True)
