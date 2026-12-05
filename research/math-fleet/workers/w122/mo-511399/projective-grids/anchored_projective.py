"""Enumerate Möbius grid recenterings directly from one rational source column."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations,permutations
from math import gcd,isqrt,prod
from pathlib import Path
import json,sys
from projective_group import marked_points
root=Path(__file__).resolve().parent

def valid(rows,n):
    p=prod(1+a*n for a in rows)
    return p>0 and isqrt(p)**2==p

def points(row,radius):
    # Include every real component using two-torsion on the native cubic.
    abc=row['abc'];scale=prod(abc);rs=[-a*b for a,b in combinations(abc,2)]
    positive=marked_points(abc,row['marks'],radius);allp=set(positive);allp.add(F(0))
    # Translation by (e,0) sends z to e + (e-e1)(e-e2)/(z-e).
    for z0 in [F(0),*positive]:
        z=z0*scale
        for e in rs:
            if z!=e:allp.add((e+F(prod(e-f for f in rs if f!=e),z-e))/scale)
    return sorted(allp)

@lru_cache(maxsize=16384)
def square_parts(n):
    from sympy import factorint
    fac={int(p):int(e) for p,e in factorint(n).items()};assert prod(p**e for p,e in fac.items())==n
    return prod(p for p,e in fac.items() if e%2),{p:e//2 for p,e in fac.items() if e>=2}

@lru_cache(maxsize=16384)
def admissible_squares(h,d,A):
    from projective_grid import all_divisors,factors
    h0,hs=square_parts(h);_,ds=square_parts(d);fs=hs.copy()
    for fac in (ds,factors(A)):
        for p,e in fac.items():fs[p]=fs.get(p,0)+e
    return [h0*e*e for e in all_divisors(fs) if h0*e*e<h*A]

def marked_gaps(h,d,a,x,limit):
    A=1+a*x;den=(d-h)*x
    if limit==0:
        # E and h have identical squarefree kernels, and E divides h d A^2.
        for E in admissible_squares(h,d,A):
            j,r=divmod(h*A-E,den)
            if r or j<=0:continue
            k,r=divmod(d*A*j,E)
            if not r and k>j:yield j,k
        return
    maxj=min(limit,(h*A-1)//den)
    if maxj<1:return
    # E=hA-(d-h)xj divides dAj. Since gcd(E,d)=gcd(A+xj,d),
    # E cannot exceed A*j*(A+xj). This lower endpoint is rigorous.
    minj=max(1,(h*A-A*maxj*(A+x*maxj)+den-1)//den)
    for j in range(minj,maxj+1):
        E=h*A-den*j;k,rem=divmod(d*A*j,E)
        if rem==0 and k>j:yield j,k

def run(row,radius,cap,gap,points_cap):
    abc=row['abc'];old=points(row,radius)
    # Low height controls which rational anchors generate charts. All group points are tested on each chart.
    anchors=sorted(old,key=lambda x:(max(abs(x.numerator),x.denominator),x))[:points_cap]
    targets={};candidates=0;seen=set()
    raw_points=[(z.numerator,z.denominator) for z in old]
    for u in anchors:
        for A,B,C in permutations([0,*abc],3):
            if C==A or not(1+B*u) or not(1+A*u) or not(1+C*u):continue
            rho=F((B-A)*(1+C*u),(C-A)*(1+B*u))
            if not 0<rho<1:continue
            h,d=rho.numerator,rho.denominator
            if gap==0 and max(h,d)>10**18:continue
            for a in range(1,cap+1):
                for x in range(1,cap//a+1):
                    for j,k in marked_gaps(h,d,a,x,gap):
                        b=a+j;c=a+k
                        if not valid((a,b,c),x):continue
                        candidates+=1;g=gcd(gcd(a,b),c);out=tuple(t//g for t in (a,b,c));hits={g*x}
                        U=(u.denominator+A*u.numerator)*(1+c*x)
                        V=(u.denominator+C*u.numerator)*(1+a*x)
                        t0=g*(U-V);t1=g*(U*C-V*A)
                        b0=c*V-a*U;b1=c*V*A-a*U*C
                        gg=gcd(gcd(t0,t1),gcd(b0,b1))
                        if b0<0 or b0==0 and b1<0:gg=-gg
                        t0,t1,b0,b1=(n//gg for n in (t0,t1,b0,b1))
                        key=(out,t0,t1,b0,b1)
                        if key in seen:continue
                        seen.add(key)
                        for zn,zd in raw_points:
                            bot=b0*zd+b1*zn
                            if not bot:continue
                            n,re=divmod(t0*zd+t1*zn,bot)
                            if not re and n>0 and valid(out,n):hits.add(n)
                        if len(hits)>=2:targets.setdefault(out,set()).update(hits)
    return dict(abc=abc,points=len(old),anchors=len(anchors),anchor_product_cap=cap,row_gap_cap=gap,charts_with_square_anchor=candidates,distinct_transfers=len(seen),models=[[list(t),sorted(s)] for t,s in sorted(targets.items())])
if __name__=='__main__':
    source,output,*args=sys.argv[1:]
    rows=json.loads(Path(source).read_text());params=list(map(int,args))
    path=Path(output);done={tuple(r['abc']) for r in map(json.loads,path.read_text().splitlines())} if path.exists() else set()
    with path.open('a') as f:
        for row in rows:
            if tuple(row['abc']) in done:continue
            r=run(row,*params);print(r['abc'],r['points'],r['charts_with_square_anchor'],len(r['models']),max((len(h) for t,h in r['models']),default=0),flush=True)
            f.write(json.dumps(r,separators=(',',':'))+'\n');f.flush()
