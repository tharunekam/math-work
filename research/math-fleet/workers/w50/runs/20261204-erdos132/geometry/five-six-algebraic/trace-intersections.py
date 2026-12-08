"""Project rational norm-curve intersections onto a unit-circle trace, retaining endpoints and quarter turns."""
import json,sys,time,collections
from pathlib import Path
from flint import fmpz_mpoly_ctx,fmpz_poly
C=fmpz_mpoly_ctx.get(('u','v'));X=fmpz_poly([0,1])
def polys(path,rev=False):
    d=json.load(open(path))['factors']
    return [C.from_dict({(b,a) if rev else (a,b):int(c) for a,b,c in row['poly']}) for row in d], [row['ids'] for row in d]
def single(p):
    if not p:return None
    v=p.to_dict();assert all(j==0 for a,j in v)
    return fmpz_poly([v.get((i,0),0) for i in range(1+max(a for a,j in v))])
def to_trace_factors(f):
    if not f:return None
    a=list(f.coeffs())
    while a and not a[0]:a.pop(0)
    if len(a)<=1:return []
    f=fmpz_poly(a);s=f.gcd(fmpz_poly(a[::-1]));out=[]
    if s.degree()<=0:return out
    s=s//s.gcd(s.derivative())
    for h,t in [(X-1,(-2,1)),(X+1,(2,1))]:
        if not s%h:s=s//h;out.append(t)
    if s.degree()<=0:return out
    a=list(map(int,s.coeffs()));assert a==a[::-1] and len(a)%2==1
    d=len(a)//2;z=fmpz_poly([a[d]]);b,c=fmpz_poly([2]),X
    for i in range(1,d+1):z+=a[d+i]*c;b,c=c,X*c-b
    out.extend(tuple(map(int,h.coeffs())) for h,_ in z.factor()[1])
    return out
def project(p,q):
    if not p.degrees()[1]:return to_trace_factors(single(p))
    if not q.degrees()[1]:return to_trace_factors(single(q))
    r=p.resultant(q,'v');assert r
    return to_trace_factors(single(r))
if __name__=='__main__':
    path,idx,start,end=sys.argv[1:5];v,ids=polys(path);i=int(idx);s=int(start);e=min(len(v),int(end));w={};t=time.monotonic()
    for j in range(s,e):
        if j==i:continue
        for f in project(v[i],v[j]):
            w.setdefault(f,set()).update(ids[j])
    print(i,e-s,len(w),sum(len(h)>6 for h in w),round(time.monotonic()-t,3))
