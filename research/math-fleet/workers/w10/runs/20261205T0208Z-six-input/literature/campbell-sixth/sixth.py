"""Exact split-contact test with the sixth mark and third coefficient unrestricted."""
from pathlib import Path
from itertools import combinations
from fractions import Fraction as Q
from collections import Counter
from math import gcd,prod,isqrt,ceil,floor
from hashlib import sha256
import argparse,json,sys
from sympy import ZZ,QQ,Poly,Rational,Symbol
from sympy.polys.rings import ring
base=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(base/'campbell'))
from contact import data,contact

def norm(five,a,b,rational=False):
    R,T=ring('T',QQ if rational else ZZ)
    x=[R(x) for x in five]+[T];e=[R.one]+[R.zero]*6
    for v in x:
        for k in range(6,0,-1):e[k]+=v*e[k-1]
    D=128;p2=-64*e[1];p1=16*(4*e[2]-e[1]**2);p0=-64*e[3]-(p2*p1).quo_ground(128)
    E=(D**2*e[4]-p1*p1-2*p2*p0).quo_ground(256)
    def adj(a):return p0*a**3-p1*a**2+p2*a-D
    pa,pb=adj(a),adj(b);delta=a-b
    A=delta*pa*pb+E*a**4*b*pb-E*a*b**4*pa
    B=-delta*pb+E*a*b**4;C=-delta*pa-E*a**4*b
    ga=D**2*prod(1+a*x for x in five)*(1+a*T)
    gb=D**2*prod(1+b*x for x in five)*(1+b*T)
    H=A*A+B*B*ga-(C*C+delta*delta*ga)*gb
    J=2*(A*B-C*delta*gb)
    P=H*H-ga*J*J
    # When E=0 the contact criterion can become degenerate. Verify nondegeneracy
    # on all integer candidates rather than claiming these extraneous roots.
    return Poly.from_dict(dict(P),Symbol('T'),domain=R.domain)
def candidate(P):
    if P.is_zero:return None
    primitive=P.clear_denoms(convert=True)[1].primitive()[1]
    # Isolating intervals of width at most 1/2 contain at most one integer.
    out=set()
    for (lo,hi),mult in primitive.intervals(inf=1,eps=Rational(1,2)):
        if ceil(lo)<=floor(hi) and primitive.eval(ceil(lo))==0:out.add(int(ceil(lo)))
    return primitive,sorted(out)
def run_row(five,a,b):
    P=norm(five,a,b);rr=candidate(P)
    row={'five':five,'a':a,'b':b,'degree':int(P.degree()) if not P.is_zero else None}
    if rr is None:return dict(row,status='identically_zero')
    p,roots=rr
    row.update(polynomialSHA256=sha256(str(p.all_coeffs()).encode()).hexdigest(),positiveRoots=roots,tested=0,branches=[],hits=[])
    for t in roots:
        if t in five:continue
        xs=tuple(five)+(t,)
        if data(xs)[4]==0:continue
        if any(isqrt(prod(1+s*x for x in xs))**2!=prod(1+s*x for x in xs) for s in [a,b]):continue
        row['tested']+=1
        for rho,F in contact(xs,a):
            f0,f1,f2,f3=F
            if not f0 or not f3 or ((f0*b-f1)*b+f2)*b!=f3:continue
            c=Q(f3,f0*a*b)
            row['branches'].append(dict(t=t,rho=rho,c=str(c)))
            if c<=0 or c.denominator!=1 or c in {a,b} or f0<0 or isqrt(f0)**2!=f0:continue
            A=sorted([a,b,int(c)]);ys=[isqrt(prod(1+s*x for s in A)) for x in xs]
            assert all(y*y==prod(1+s*x for s in A) for x,y in zip(xs,ys))
            row['hits'].append(dict(A=A,xs=xs,ys=ys))
    return dict(row,status='complete')
def main():
    ap=argparse.ArgumentParser();ap.add_argument('mode',choices=['published','box','control']);ap.add_argument('n',type=int,nargs='?',default=8);ap.add_argument('m',type=int,nargs='?',default=12);args=ap.parse_args()
    if args.mode=='control':
        a,b=Q(4),Q(-1,6);xs=[3,4,11,16,30,38]
        rows=[]
        for i in range(6):
            five=xs[:i]+xs[i+1:];p=norm(five,a,b,True);assert not p.is_zero and p.eval(xs[i])==0
            r,roots=candidate(p);assert xs[i] in roots
            rows.append(dict(removed=xs[i],roots=roots,degree=int(p.degree())))
        print(json.dumps(rows));return
    if args.mode=='published':
        models=json.loads((base.parent/'chebyshev/prior-models.json').read_bytes())['models']
        rows=((v['x'],a,b) for v in models if len(v['x'])==5 for a,b in combinations(v['abc'],2))
    else:rows=((v,a,b) for v in combinations(range(1,args.n+1),5) for a,b in combinations(range(1,args.m+1),2))
    for five,a,b in rows:print(json.dumps(run_row(five,a,b),separators=(',',':')),flush=True)
if __name__=='__main__':main()
