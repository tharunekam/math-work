"""Verify the polynomial identities and exhaustive parameter exclusions with FLINT."""
from flint import fmpz_poly as P,fmpz
from itertools import combinations,product
from math import prod,isqrt
from fractions import Fraction as F
from pathlib import Path
import json,sys
root=Path(__file__).resolve().parent
one=P([1]);zero=P();T=P([0,1])
def load(s):return json.loads((root/s).read_bytes())
def mult(A,B):
    z=[P() for _ in range(len(A)+len(B)-1)]
    for i,a in enumerate(A):
        for j,b in enumerate(B):z[i+j]+=a*b
    return z
def linear_roots(vals):
    while vals and vals[-1]==0:vals.pop()
    if len(vals)<=1:return set()
    if len(vals)==2:return {F(-vals[0],vals[1])}
    c,b,a=vals;d=b*b-4*a*c
    if d<0 or isqrt(d)**2!=d:return set()
    return {F(-b+sg*isqrt(d),2*a) for sg in (-1,1)}
def positive(f,lo,strict=True):
    z=f(T+lo)
    return all(c>=0 for c in z.coeffs()) and (not strict or z[0]>0)
def finite(f,low,high):
    if high<=low:return []
    # A Chinese-remainder wheel is built from independent prime square tests.
    # Independent integer filtering at later primes works directly on its progressions.
    tab=[]
    for p in (3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103):
        squares={r*r%p for r in range(p)}
        residues={i for i in range(p) if int(f(i))%p in squares}
        tab.append((len(residues)/p,p,residues))
    tab.sort(key=lambda z:(z[0],z[1]))
    base=[0];step=1;remaining=[]
    for density,p,rs in tab:
        if step*p>min(1000000,max(200,high*2)):remaining.append((p,rs));continue
        base=[v for a in base for v in range(a,step*p,step) if v%p in rs];step*=p
    out=[]
    for b in base:
        for k in range(b,high,step):
            if k<low or any(k%p not in rs for p,rs in remaining):continue
            v=f(k)
            if v>=0 and v.is_square():out.append(k)
    return sorted(out)
def run(name):
    lo=2 if name=='sadowski' else 3
    fam=load(f'family-{name}.json');a=list(map(P,fam['coefficients']));X=list(map(P,fam['inputs']));Y=list(map(P,fam['ordinates']))
    assert all(positive(c,lo) for c in a) and all(positive(a[i+1]-a[i],lo) for i in (0,1))
    assert X[0]==0 and all(positive(z,lo) for z in X[1:])
    for i,j in combinations(range(5),2):
        z=X[j]-X[i];assert positive(z,lo) or positive(-z,lo)
    Fpoly=[one]
    for c in a:Fpoly=mult(Fpoly,[one,c])
    for x,y in zip(X,Y):assert y*y==prod((1+c*x for c in a),start=one)
    divs={z['id']:z for z in load(f'divisor-{name}.json')['cases']}
    runge=dict(load(f'runge-{name}.json'))
    finite_records={z['id']:z for z in load(f'all-height-{name}.json')['cases']}
    actual=load(f'interpolation-{name}.json');assert len(actual)==40
    expected=[(i,(1,*s)) for i in combinations(range(5),4) for s in product((1,-1),repeat=3)]
    residual_hits=[];verified_divisors=verified_lacunary=0
    for idx,r in enumerate(actual):
        inds,signs=expected[idx];assert tuple(r['indices'])==inds and tuple(r['signs'])==signs
        Delta=prod((X[j]-X[i] for i,j in combinations(inds,2)),start=one);L=[zero]*4;Z=[one]
        for i in inds:Z=mult(Z,[-X[i],one])
        for i,sig in zip(inds,signs):
            u=one;v=[one]
            for j in inds:
                if i!=j:u*=X[i]-X[j];v=mult(v,[-X[j],one])
            c,rem=divmod(Delta,u);assert not rem
            for j,b in enumerate(v):L[j]+=sig*Y[i]*c*b
        actual_rhs=mult(L,L)
        for j,z in enumerate(Fpoly):actual_rhs[j]-=Delta**2*z
        H=list(map(P,r['residual']));raw=mult(Z,H);at=next(i for i,v in enumerate(raw) if v)
        common=H[0]
        for h in H[1:]:common=common.gcd(h)
        assert common.degree()==0
        for j in range(len(actual_rhs)):
            assert actual_rhs[j]*raw[at]==actual_rhs[at]*(raw[j] if j<len(raw) else zero)
        if idx in divs:
            z=divs[idx]['parameters'];g=P(z['g']);U=P(z['U']);V=P(z['V']);N=z['N'];C,B,A=H
            assert (A%g)==0 and (B%g)==0 and U*g+V*C==N
            fac={int(q):e for q,e in z['factors'].items()};assert all(fmpz(q).is_prime() for q in fac) and prod(q**e for q,e in fac.items())==N
            ds=[prod(v) for v in product(*(tuple(q**i for i in range(e+1)) for q,e in fac.items()))]
            ks={int(k) for d in ds for sg in (-1,1) for k,m in (g-sg*d).roots()}
            assert sorted(ks)==z['ks']
            hits=[]
            for k in sorted(ks):
                if k<lo:continue
                for n in sorted(linear_roots([int(h(k)) for h in H])):
                    if n.denominator==1:
                        x=n.numerator;v=prod(1+x*int(q(k)) for q in a);assert v>=0 and isqrt(v)**2==v
                        hits.append([k,x,isqrt(v)])
                        assert x<=0 or any(x==h(k) for h in X)
            assert hits==divs[idx]['integral_points'];verified_divisors+=1
        if idx in runge:
            C,B,A=H;D=B*B-4*A*C;f=P(r['discriminant']);square=(D*f).sqrt();assert square*square==D*f
            z=runge[idx];Q=P(z['Q']);R=P(z['R']);L=z['L'];B0=z['cut']
            assert L**2*f==Q*Q+R and all(positive(k,B0) for k in (2*Q-1+R,2*Q-1-R)) and (positive(R,B0) or positive(-R,B0))
            ks=finite(f,lo,B0);assert ks==finite_records[idx]['square_parameters']
            exceptional={int(k) for p in (D,A) if p for k,m in p.roots() if k>=lo}
            roots=[]
            for k in sorted(set(ks)|exceptional): 
                for n in sorted(linear_roots([int(h(k)) for h in H])):roots.append([k,str(n)])
            assert roots==[[k,n] for k,ns in finite_records[idx]['rational_roots'] for n in ns]
            residual_hits.extend((idx,*v) for v in roots);verified_lacunary+=1
        if idx not in runge and idx not in divs:
            if len(H)==1:assert H[0].degree()==0;continue
            C,B,A=H;roots=[X[i] for i in range(5) if C+B*X[i]+A*X[i]**2==0]
            assert (len(roots)==2 or (len(roots)==1 and B==-2*A*roots[0]));assert A.degree()==0
    out=dict(family=name,polynomials=40,verified_divisor_cases=verified_divisors,verified_Runge_cases=verified_lacunary,
        rational_residuals_in_Runge_cases=residual_hits,additional_positive_integral_inputs=[])
    (root/f'interpolation-replay-{name}.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print(out,flush=True)
if __name__=='__main__':run(sys.argv[1])
