"""An explicit one-pole auxiliary function on the five-column square-root curve."""
import argparse,hashlib,json
from fractions import Fraction as F
from itertools import combinations
from math import gcd,lcm,prod
from pathlib import Path
from sympy import Matrix
from nine_prime_norm import bit

D=6
EVEN=[s for s in range(32) if s.bit_count()%2==0]
def signature(mask,pattern):
    return prod(1-2*bit(pattern,i) for i in range(5) if mask&(1<<i))
def series(ds,exponent,degree):
    p=[F(1)]+[F(0)]*degree
    for d in ds:
        f=[F(1)]
        for i in range(1,degree+1):
            f.append(f[-1]*(exponent-i+1)*d/i)
        p=[sum(p[i]*f[k-i] for i in range(k+1)) for k in range(degree+1)]
    return p
def construct(columns):
    ds=[a-columns[0] for a in columns]
    ds_by_mask={s:[ds[i] for i in range(5) if s & (1<<i)] for s in EVEN}
    coeff={s:series(vals,F(-1,2),D) for s,vals in ds_by_mask.items()}
    sys=Matrix([[coeff[s][j-1] for j in range(1,D+1)] for s in EVEN if s.bit_count()==4])
    vectors=sys.nullspace()
    assert vectors
    a=[F(x) for x in vectors[0]]
    pol={}
    for s in EVEN:
        w=s.bit_count()//2
        pol[s]=[sum(a[j-1]*coeff[s][j-w-e] for j in range(max(1,w+e),D+1)) for e in range(D-w+1)]
    mult=lcm(*(x.denominator for row in pol.values() for x in row))
    div=gcd(*(int(x*mult) for row in pol.values() for x in row))
    pol={s:[int(x*mult)//div for x in v] for s,v in pol.items()}
    # Independent verification: expand each weighted basis term using
    # exponent +1/2 and sum positive Laurent coefficients at all 16 branches.
    leading={}
    for s in EVEN:
        w=s.bit_count()//2
        plus=series(ds_by_mask[s],F(1,2),D)
        leading[s]=[sum(c*plus[e+w-k] for e,c in enumerate(pol[s]) if e+w>=k) for k in range(1,D+1)]
    for v in range(16):
        residue=[sum(signature(s,v)*leading[s][k] for s in EVEN) for k in range(D)]
        assert any(residue)==(v==0)
    C=max([1,*map(abs,ds)])
    B=sum(abs(h)*(2*C)**e*(3*C)**(s.bit_count()//2) for s,pp in pol.items() for e,h in enumerate(pp))
    return pol,B,sys.rank()
def evaluate(pol,s,roots):
    X=roots[0]**2
    return sum(signature(mask,s)*sum(c*X**k for k,c in enumerate(p))*prod(roots[i] for i in range(5) if mask&(1<<i)) for mask,p in pol.items())
def manufacture(primes,patterns):
    Q=prod(p**e for p,e in primes);M=Q**2; roots=[]
    for i in range(5):
        a=0
        for (p,e),s in zip(primes,patterns):
            mod=p**(2*e);r=1-2*bit(s,i)
            if p==2 and e>=2 and i%2==0:r+=mod//2
            a+=r*(M//mod)*pow(M//mod,-1,mod)
        roots.append(F(a%M+(i+1)*M,Q))
    cols=[int(x*x-F(1,M)) for x in roots]
    assert all(x*x==F(1,M)+c for x,c in zip(roots,cols))
    return cols,roots
def checks():
    cases=[]
    base=[3,5,7,11,13,17,19,23,29,31,37,41,43,47]
    for e2 in (0,1,3):
        # Fourteen effective patterns, including the difficult non-neutral
        # power of two in the last example. Real square roots are positive.
        labels=[s for s in range(16) if s not in (3,12)]
        primes=[(p,1) for p in base];patterns=labels[:]
        if e2==1:primes=[(2,1)]+primes;patterns=[0]+patterns
        if e2==3:primes=[(2,3)]+primes[:-1]
        cols,roots=manufacture(primes,patterns)
        pol,B,rank=construct(cols)
        active=set(labels); omitted=set(range(1,16))-active
        vals=[evaluate(pol,s,roots) for s in range(16)]
        assert all((2**(2*D)*vals[s]).denominator==1 and abs(vals[s])<=B for s in omitted)
        assert all(abs(vals[s])<=B for s in range(1,16))
        digest=hashlib.sha256(json.dumps(pol,sort_keys=True,separators=(',',':')).encode()).hexdigest()
        cases.append({"two_adic_exponent":e2,"reduced_root_denominator":str(roots[0].denominator),"matrix_rank":rank,"omitted_nonreal_patterns":sorted(omitted),"certified_rational_value_denominators":[vals[s].denominator for s in sorted(omitted)],"archimedean_bound_digits":len(str(B)),"coefficient_sha256":digest})
    return cases
if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__);a.add_argument('--output',type=Path,required=True);args=a.parse_args()
    result=checks();args.output.write_text(json.dumps(result,indent=2)+"\n");print(result)

def fiber(columns,coefficients,pole,j):
    """Find all rational rows in the specified auxiliary-value fiber."""
    from sympy import Poly
    from cycle_ratios import qroot
    from nine_prime_norm import radical_norm
    shifted=[c-columns[0] for c in columns]
    def builder(t,one,zero,times):
        out={}
        for mask,cs in coefficients.items():
            z=Poly.from_list(list(reversed(cs)),t,domain="ZZ")
            z=z.mul_ground(2**(2*D)*signature(mask,pole))
            if z:out[mask]=z
        out[0]=out.get(0,zero)-one.mul_ground(j)
        return {k:v for k,v in out.items() if v}
    norm=radical_norm(shifted,builder).sqf_part()
    rows=set()
    for value in norm.ground_roots():
        x=F(value)
        roots=[qroot(x+c) for c in shifted]
        if all(v is not None for v in roots):
            rows.add(x-columns[0])
    return rows,norm

def enumerate_rows(columns,integer_window=None):
    """Enumerate the certified finite interval, or a specified subinterval."""
    coefficients,bound,_=construct(columns)
    limit=2**(2*D)*bound
    lo,hi=(-limit,limit) if integer_window is None else integer_window
    if not -limit<=lo<=hi<=limit:raise ValueError("window outside certified interval")
    seen=set()
    for pole in range(1,16):
        for j in range(lo,hi+1):
            rows,_=fiber(columns,coefficients,pole,j)
            for row in sorted(rows-seen):
                seen.add(row)
                yield row
