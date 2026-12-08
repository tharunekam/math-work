"""Signed edge relations and exact norm polynomials for five rational square roots."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import gcd,prod
import argparse,hashlib,json
from pathlib import Path

EDGES=tuple(combinations(range(5),2))
def bit(s,i):
    return ((s>>(i-1))&1) if i else 0
def sign(s,edge):
    return 1-2*(bit(s,edge[0]) ^ bit(s,edge[1]))
def cycles(patterns):
    for e,f in combinations(EDGES,2):
        if set(e).isdisjoint(f) and len({(sign(s,e),sign(s,f)) for s in patterns})<4:
            return True
    return False
def find_relation(patterns,k):
    points=[tuple(sign(s,e) for s in patterns) for e in EDGES]
    seen={}
    for group in combinations_with_replacement(range(10),k):
        col=tuple(map(sum,zip(*(points[i] for i in group))))
        previous=seen.setdefault(col,[])
        for old in previous:
            if set(group).isdisjoint(old):return old,group
        previous.append(group)
    return None
def radical_norm(columns,build):
    """Take the exact norm of an element constructed in the square-root basis."""
    from sympy import Poly,Symbol
    t=Symbol("t")
    one,zero=Poly(1,t,domain="ZZ"),Poly(0,t,domain="ZZ")
    solids=[one]
    for i,a in enumerate(columns):
        solids.extend(f*Poly(t+a,t,domain="ZZ") for f in solids[:])
    def times(F,G):
        out={}
        for s,x in F.items():
            for v,y in G.items():
                mask=s^v
                out[mask]=out.get(mask,zero)+(x*y)*solids[s&v]
        return {s:x for s,x in out.items() if x}
    z=build(t,one,zero,times)
    for i in range(5):
        b=1<<i
        # Multiply by the conjugate; compute A²−(t+c_i)B² directly.
        lo={s:x for s,x in z.items() if not s&b}
        hi={s^b:x for s,x in z.items() if s&b}
        z=times(lo,lo)
        for s,x in times(hi,hi).items():z[s]=z.get(s,zero)-solids[b]*x
        z={s:x for s,x in z.items() if x}
    assert list(z)==[0]
    return z[0]
def norm_poly(columns,positive,negative,m,n):
    """Return the exact norm of n·∏Y_pos−m·∏Y_neg as a ZZ polynomial."""
    def builder(t,one,zero,times):
        def edge_product(which,scale):
            a={0:one.mul_ground(scale)}
            for k in which:
                i,j=EDGES[k];a=times(a,{1<<i:one,1<<j:one})
            return a
        z=edge_product(positive,n)
        for s,x in edge_product(negative,m).items():z[s]=z.get(s,zero)-x
        return {s:x for s,x in z.items() if x}
    return radical_norm(columns,builder)

def known_fraction(roots,edge_lists):
    vals=[prod(roots[i]+roots[j] for i,j in (EDGES[k] for k in v)) for v in edge_lists]
    return Fraction(vals[0],vals[1])
def control(patterns,k):
    primes=[3,5,7,11,13,17,19,23,29]
    q=prod(primes);M=q*q
    nums=[]
    for i in range(5):
        u=sum((1-2*bit(s,i))*(M//(p*p))*pow(M//(p*p),-1,p*p) for p,s in zip(primes,patterns))
        nums.append(u%M+(i+1)*M)
    cols=[(u*u-1)//M+7 for u in nums]
    roots=[Fraction(u,q) for u in nums]; row=Fraction(1,M)-7
    assert all(u*u%M==1 and gcd(u,q)==1 for u in nums)
    assert all(x*x==row+c for x,c in zip(roots,cols)) and not cycles(patterns)
    pos,neg=find_relation(patterns,k)
    ratio=known_fraction(roots,(pos,neg))
    for fs,v in ((pos,ratio.numerator),(neg,ratio.denominator)):
        assert prod(abs(cols[i]-cols[j]) for i,j in (EDGES[e] for e in fs))%v==0
    polynomial=norm_poly(cols,pos,neg,ratio.numerator,ratio.denominator)
    assert polynomial.eval(row)==0
    squarefree=polynomial.sqf_part()
    assert squarefree.eval(row)==0 and polynomial.degree()<=16*k
    # Independently factor the norm built from small known signed roots to
    # exercise the rational-root extraction on the same relation pattern.
    tiny=[Fraction(x) for x in (2,3,7,9,16)];tiny_row=Fraction(-9)
    tiny_cols=[int(x*x-tiny_row) for x in tiny]
    r=known_fraction(tiny,(pos,neg))
    poly2=norm_poly(tiny_cols,pos,neg,r.numerator,r.denominator)
    groots={Fraction(v) for v in poly2.sqf_part().ground_roots()}
    assert tiny_row in groots
    digest=hashlib.sha256(",".join(str(s) for s in squarefree.all_coeffs()).encode()).hexdigest()
    return {"support":patterns,"root_denominator":q,"root_numerators":nums,"columns":cols,"offset":str(row),"relation":[pos,neg],"ratio":str(ratio),"norm_degree":polynomial.degree(),"squarefree_degree":squarefree.degree(),"squarefree_coefficients_sha256":digest,"small_fixture_rational_roots":sorted(map(str,groots))}
def run():
    counts=Counter();reps={}
    for extra in combinations(range(1,16),8):
        S=(0,)+extra
        if cycles(S):
            counts["four-cycle"]+=1;continue
        for k in (1,2,3,4,5):
            found=find_relation(S,k)
            if found:
                counts[str(k)]+=1;reps.setdefault(k,S);break
        else:raise AssertionError("no relation of degree at most 5")
    return {"normalized_nine_pattern_sets":sum(counts.values()),"relation_counts":dict(counts),"nine_prime_controls":[control(s,k) for k,s in sorted(reps.items())]}
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("--output",type=Path,required=True)
    args=p.parse_args();v=run();args.output.write_text(json.dumps(v,indent=2)+"\n")
    print(v["relation_counts"],[(r["norm_degree"],r["squarefree_degree"]) for r in v["nine_prime_controls"]])
