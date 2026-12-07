import sympy as sp,math,json,itertools
from fractions import Fraction as F
from pathlib import Path
B={2,3,5,7,19,31,223,607};SAT={3,5,7,19}
K=[13313,39937,1238926361552897];U=F(4196191,4194304)
def proofset_ok(primes):
 sources={}
 for q in primes:
  for p in sp.factorint(q+1):
   if p==2:continue
   if p in sources or p in SAT:return False
   sources[p]=q
 return math.prod(F(p+1,p) for p in primes)<U
def scan(limit):
 closure={};positive=[]
 for q in sp.primerange(2223,limit):
  supp=sp.factorint(q+1); dependencies=set(); ok=True
  for p,e in supp.items():
   if p==2:continue
   if p in SAT or e>1:ok=False;break
   if p in B:continue
   if p not in closure:ok=False;break
   dependencies|=closure[p]
  if not ok:continue
  c=dependencies|{q}
  if not proofset_ok(c):continue
  closure[q]=c; positive.append(q)
 return [{'q':q,'forcedOutsideBase':sorted(closure[q])} for q in positive]
rows=[]
for k in range(4,17):
 remaining=F(2101,2097)/math.prod(F(z+1,z-2-k) for z in K)
 low=math.ceil(k+2+F(k+3,remaining-1))
 limit=2*min(low,min(K))-1; nums=scan(limit)
 rows.append(dict(k=k,extraRepeatedFloor=low,simpleExclusiveLimit=limit,allowed=nums))
 print(k,low,limit,[n['q'] for n in nums],flush=True)
Path(__file__).with_name('finite-window-survey.json').write_text(json.dumps(rows,indent=2)+'\n')
