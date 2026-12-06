import json, numpy as np
from scipy.optimize import linprog

def det(a,b,c):
 return (a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]))%3
pts=[(a,b,c) for a in range(3) for b in range(3) for c in range(3) if (a or b or c)==1]
pg=[m for m in range(8192) if m.bit_count()==3 and not det(*[pts[i] for i in range(13) if m>>i&1])]
pairs=[m for m in range(8192) if m.bit_count()==2]
fours=[m for m in range(8192) if m.bit_count()==4]
assert (len(pg),len(pairs),len(fours))==(52,78,715)
count=0; excluded=0
for line in open('ten-prefix-cert.stdout'):
 if not line.startswith('PREFIX '):continue
 _,d,*E=line.split();d=int(d);E=list(map(int,E));assert len(E)==len(set(E))==15
 retained=[t for i,t in enumerate(pg) if not d>>i&1]
 rows=[f for f in fours if all(t&f!=t for t in retained+E)]
 A=np.array([[int(p&f==p) for f in rows] for p in pairs],dtype=np.int64)
 sol=linprog(-np.ones(len(rows)),A_ub=A,b_ub=np.ones(len(pairs)),bounds=(0,None),method='highs')
 found=False;count+=1
 if sol.success and -sol.fun>12:
  for scale in list(range(1,257))+[512,1024,4096,1000000]:
   for rounding in (np.rint,np.floor):
    w=list(map(int,rounding(np.maximum(sol.x,0)*scale)));b=max(sum(x for f,x in zip(rows,w) if p&f==p) for p in pairs)
    if sum(w)<=12*b:continue
    assert all(x>=0 for x in w) and all(sum(x for f,x in zip(rows,w) if p&f==p)<=b for p in pairs)
    print(json.dumps({'case':count,'seed':d,'status':'excluded','bound':b,'sum':sum(w),'rows':[(f,x) for f,x in zip(rows,w) if x]},separators=(',',':')),flush=True)
    found=True;excluded+=1;break
   if found:break
 if not found:print(json.dumps({'case':count,'seed':d,'status':'unknown','lp':float(-sol.fun) if sol.success else None}),flush=True)
assert count==14
print(json.dumps({'cases':count,'excluded':excluded,'unknown':count-excluded}))
