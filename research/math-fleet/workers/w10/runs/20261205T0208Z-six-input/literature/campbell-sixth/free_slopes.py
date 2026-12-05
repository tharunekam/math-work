"""Eliminate empty real slope cones in the unrestricted sixth-mark family."""
from collections import Counter
from itertools import combinations
from pathlib import Path
from math import isqrt,prod
import argparse,json,sys
from sympy import Poly,Symbol,ZZ,Rational,ceiling,floor,integer_nthroot
from sympy.polys.rings import ring
base=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(base/'campbell'))
from all_slopes import relation,cap,analyze,det
from contact import data

def polynomial_flags(five):
    R,t=ring('t',ZZ);e=[R.one]+[R.zero]*6
    for v in [*five,t]:
        for k in range(6,0,-1):e[k]+=v*e[k-1]
    D=128;p2=-64*e[1];p1=16*(4*e[2]-e[1]**2);p0=-64*e[3]-(p2*p1).quo_ground(128)
    E=(D**2*e[4]-p1*p1-2*p2*p0).quo_ground(256)
    K0=p0*p0-D**2*e[6];K1=2*p1*p0+D**2*e[5]
    cols=[(E*E,-2*E*p0,K0),(2*E*p0,-2*(K0+E*p1),K1),(K0+2*E*p1,-2*(K1+E*p2),-2*D*E),(K1+2*E*p2,2*D*E,R.zero)]
    h=[(-1)**i*det(*(cols[:i]+cols[i+1:])) for i in range(4)]
    g=h[0].gcd(h[1]).gcd(h[2]).gcd(h[3]);assert g
    h=[p.exquo(g) for p in h]
    assert all(sum(v*cols[i][j] for i,v in enumerate(h))==0 for j in range(3))
    a,b,c,d=h
    flags=[a+3*b+3*c+d,b+2*c+d,c+d,d]
    return [Poly.from_dict(dict(f),Symbol('t'),domain=ZZ) for f in flags]
def bound(five):
    A=sum(five)+5;q,exact=integer_nthroot(4096*A**4,3)
    return max(256*A,int(q)+(not exact))
def range_status(flags,t):
    z=[(int(f.eval(t))>0)-(int(f.eval(t))<0) for f in flags]
    s=next((p for p in reversed(z) if p),0)
    assert s
    return z[0]*s>0 and all(y*s>=0 for y in z[1:])
def intervals(flags,T):
    critical={1,T}
    for p in flags:
        if p.is_zero:continue
        for (lo,hi),m in p.intervals(inf=1,sup=T,eps=Rational(1,4)):
            critical.update(range(max(1,int(floor(lo))-1),min(T,int(ceiling(hi))+1)+1))
    v=sorted(critical);r=[]
    for i,t in enumerate(v):
        if i and v[i-1]+1<t:r.append((v[i-1]+1,t-1))
        r.append((t,t))
    active=[]
    for l,h in sorted(r):
        v1=range_status(flags,l);v2=range_status(flags,h)
        assert v1==v2
        if not v1:
            if active and active[-1][1]+1==l:active[-1][1]=h
            else:active.append([l,h])
    return active
def solve(five,max_steps):
    T=bound(five);f=polynomial_flags(five);rr=intervals(f,T-1)
    cnt=sum(h-l+1 for l,h in rr);z=dict(five=five,Tbound=T,active=rr,activeCount=cnt)
    if cnt>max_steps:return dict(z,status='preflight-wide')
    st=Counter(); hits=[]
    for l,hi in rr:
        for t in range(l,hi+1):
            if t in five:continue
            xs=(*five,t);h=relation(xs)
            if h is None:continue
            M=cap(h);st['maxLeastSlope']=max(st['maxLeastSlope'],M)
            if M>max_steps:return dict(z,status='preflight-high-slope',at=t,cap=M)
            st['sextets']+=1;st['leastSlopes']+=M
            for a in range(1,M+1):
                g=prod(1+a*x for x in xs)
                if isqrt(g)**2!=g:continue
                st['squareProduct']+=1
                v=dict(charts=0,positiveRatio=0,squareConstant=0,hits=[])
                analyze(xs,a,v);hits.extend(v.pop('hits'));st.update(v)
    return dict(z,status='complete',counts=dict(st),hits=hits)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('mode',choices=['published','box']);p.add_argument('k',type=int);p.add_argument('budget',type=int);args=p.parse_args()
    if args.mode=='published':
        src=json.loads((base.parent/'chebyshev/prior-models.json').read_bytes())['models']
        work=[r['x'] for r in src if len(r['x'])==5]
    else:work=list(combinations(range(1,args.k+1),5))
    for v in work:print(json.dumps(solve(v,args.budget),separators=(',',':')),flush=True)
