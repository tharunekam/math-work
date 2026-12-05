"""Compare exact moving-window solutions with all cells kept by the grid filter."""
import json,subprocess
from collections import defaultdict
from fractions import Fraction as F
from math import prod,isqrt
from pathlib import Path
source=(Path(__file__).resolve().parent.parent/'uniform-centres-sharp.js').read_text().split('if (require.main')[0].replace('if (keep) {','if (keep) { (globalThis.tr[k+"/"+rec.d]??=[]).push(index);')
left,right=F(5,8),F(7,8);step=F(1,2048)
def run(ks,radius):
 lo,hi=ks[0],ks[-1]
 code=source+f'globalThis.tr={{}}; enclosure(17,11,{lo},{hi},30,43,{radius}); console.log(JSON.stringify(tr));'
 out=subprocess.run(['node','-'],input=code,text=True,capture_output=True,check=True)
 result={k:set(v) for k,v in json.loads(out.stdout).items()}
 P=max(p for p in range(1,60) if p**43<=2**(30*hi))
 primes=[p for p in range(2,P+1) if all(p%q for q in range(2,isqrt(p)+1))]
 den=prod(primes)
 values={k:[0]*(2*radius) for k in ks};events=defaultdict(list)
 for k in ks:
  ps=[p for p in primes if p**43<=2**(30*k)]; scale=2**k; h=F(1,scale)
  fac=scale*den//prod(ps); atoms=[(F(1),1)]
  for p in ps: atoms=[(r,w*(p-1)) for r,w in atoms]+[(r*F(p-1,p),w) for r,w in atoms]
  for r,w in atoms:
   j=(r-left)//h
   if -radius<=j<radius:values[k][j+radius]+=w*fac
   for j in range(-radius,radius+1):
    t=r-j*h
    if left<=t<right:events[t].append((k,j,w*fac))
 true={d:set() for d in (10,4,2)}
 def collect(a,b):
  l=max(0,(a-left)//step);r=min(511,(b-left)//step)
  low=min(min(v) for v in values.values()); top=max(max(v) for v in values.values())
  for d in true:
   if (d-1)*top<=(d+1)*low and 32*d*low>=(d-1)*den and d*top<=32*(d+1)*den:true[d].update(range(l,r+1))
 collect(left,left); prev=left
 for t,ev in sorted(events.items()):
  if t>prev:collect(prev,t)
  for k,j,w in ev:
   if j<radius:values[k][j+radius]-=w
   if j>-radius:values[k][j+radius-1]+=w
  prev=t
 collect(prev,right)
 report=[]
 for d,truth in true.items():
  encl=result.get(f'{hi}/{d}',set())
  assert truth<=encl,(ks,radius,d,truth-encl)
  report.append((d,len(truth),len(encl)))
 print(ks,radius,len(events),report,flush=True)
for ks,rad in [([6],1),([7],1),([8],4),([6,7,8],4)]:run(ks,rad)
