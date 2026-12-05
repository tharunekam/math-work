"""Bound every integer parameter for square-leading residual discriminants."""
from fractions import Fraction as F
from math import isqrt,lcm,gcd
from pathlib import Path
from collections import Counter
import json,sys
root=Path(__file__).resolve().parent
def square_poly(a):
    v=[0]*(2*len(a)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(a):v[i+j]+=x*y
    return v
def parameters(f):
    n=(len(f)-1)//2;k=isqrt(f[-1]);assert k*k==f[-1] and len(f)==2*n+1 and n>0
    q=[F(0)]*(n+1);q[n]=F(k)
    for j in range(n-1,-1,-1):
        q[j]=F(f[j+n]-sum(q[i]*q[j+n-i] for i in range(j+1,n)),2*k)
    L=lcm(*(z.denominator for z in q));Q=[int(z*L) for z in q]
    R=[z*L*L-c for z,c in zip(f,square_poly(Q))];assert not any(R[n:])
    R=R[:n]
    # For positive k≥B, 2Q(k)−1−R(k), 2Q(k)−1+R(k), and
    # whichever sign of R(k) has positive leading coefficient are strictly positive.
    def positive(p,B):
        j=next((i for i in range(len(p)-1,-1,-1) if p[i]),None)
        if j is None:return False
        # Every Taylor coefficient at B is nonnegative, and the constant is positive.
        vals=p[:j+1];i=0
        while vals:
            value=0
            for a in reversed(vals):value=value*B+a
            if value<0 or (i==0 and value==0):return False
            vals=[t*u for t,u in enumerate(vals)][1:];i+=1
        return True
    if not any(R):return dict(Q=Q,R=R,L=L,cut=None)
    sg=next(1 if r>0 else -1 for r in reversed(R) if r)
    R=R+[0]
    polys=[[2*q+z*r-int(i==0) for i,(q,r) in enumerate(zip(Q,R))] for z in (-1,1)]+[[sg*r for r in R]]
    hi=1
    while not all(positive(p,hi) for p in polys):hi*=2
    low=0
    while hi>low+1:
        mid=(hi+low)//2
        if all(positive(p,mid) for p in polys):hi=mid
        else:low=mid
    return dict(Q=Q,R=R,L=L,cut=hi)
def run(name):
    a=json.loads((root/f'interpolation-{name}.json').read_bytes())
    out=[]
    for j,z in enumerate(a):
        f=z['discriminant']
        if len(f)<=1 or not z['runge']:continue
        r=parameters(f);out.append([j,r])
    (root/f'runge-{name}.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print(name,sorted((r['cut'],j,len(str(r['L']))) for j,r in out),flush=True)
if __name__=='__main__':run(sys.argv[1])
