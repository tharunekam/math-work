from functools import cache,lru_cache
from pathlib import Path
import json
root=Path(__file__).resolve().parents[1]
receipt=json.loads((root/'dyadic-positive-v2/bridge-bound40.json').read_text())
terms=[z for z in json.loads((root/'fresh-positive/cubic-terminal-100m.json').read_text())['terminal_rows'] if z[1]<=10**7]
cache_rows=json.loads((root/'fresh-positive/quintic-terminal-cache.json').read_text())['rows']
assert sorted(terms)==sorted(r for r in cache_rows if r[1]<=10**7)
@lru_cache(30000)
def inverse(b,d):
 if b<0:return []
 todo=[(d,0)]
 for j,c in enumerate(str(b)):
  diff=int(c);scale=10**(len(str(b))-j-1);t=[]
  for high,e in todo:
   for lo in ({high+diff,high-diff}&set(range(10))):
    t.append((lo,e+(high-lo)*scale))
  todo=t
 return todo
@lru_cache(50000)
def forward(e,d):
 h=len(str(abs(e)))+2
 a=10**h
 numerator=(a-1)//9*(e+d)%a
 ds=[int(c) for c in str(numerator).zfill(h)[::-1]]
 s=0;last=d
 for j,next_digit in enumerate(ds):
  s+=abs(next_digit-last)*10**j;last=next_digit
 return s,last
for s,r,top,d in terms: assert forward((9-r*r)//8-d,d)==(5*s*(s+1),top)
@lru_cache(30000)
def low(r1,r2):
 rows=[]
 for a,u,lowdigit,_ in terms:
  for r in (-u,u):
   v,d1=forward(-r*r1//4,lowdigit)
   s,rem=divmod(v,5*(2*a+1))
   if rem:continue
   v,d2=forward(-(r1*r1+2*r*r2)//8,d1)
   t,rem=divmod(v-5*s*s,5*(2*a+1))
   if not rem:rows.append((a,r,s,t,d2))
 return rows
stats=[0]*9; finalists=[]
for d11,e12 in inverse(20,2):
 r4=-e12
 for s5 in range(1,41):
  for d10,e11 in inverse(20*s5,d11):
   r3=-e11
   if r3%20 or not r3:continue
   for s4 in range(-40,41):
    for d9,e10 in inverse(5*(s5*s5+4*s4),d10):
     r2=-e10
     if r2%20 or not r2:continue
     for s3 in range(-40,41):
      for d8,e9 in inverse(10*(2*s3+s4*s5),d9):
       r1=-e9
       if r1%20 or not r1:continue
       stats[0]+=1
       for a,r,s,t,d in low(r1,r2):
        if (r+r1+r2+r3+r4+4)%3:continue
        stats[1]+=1
        R=[r,r1,r2,r3,r4,0,0,0,4]
        S=[a,s,t,s3,s4,s5,2]
        for deg in range(3,9):
         lin=S[deg] if deg<len(S) else 0
         target=5*(lin+sum(x*y for i,x in enumerate(S) for j,y in enumerate(S) if i+j==deg))
         v,d=forward(-sum(x*y for i,x in enumerate(R) for j,y in enumerate(R) if i+j==deg)//8,d)
         if v!=target:break
         stats[deg-1]+=1
        else:
         if d==d8:finalists.append([R,S])
print(len(terms),stats,finalists,flush=True)
assert [len(terms),stats,finalists]==[54,[227319,371371,6,0,0,0,0,0,0],[]]
