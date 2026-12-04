"""Thirteen hull subangles of a diameter cycle with leaves, in two side lengths."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from c13_binary_words import I, T, Z, normpoly, powmod
from sympy import cyclotomic_poly, Poly, QQ


def shapes():
    for h in range(2,6):
        r=2*h+1
        for w in product(range(3),repeat=r):
            if sum(w)!=13-r or w!=min(s[i:]+s[:i] for s in [w,w[::-1]] for i in range(r)):
                continue
            core=[]; owner=[]
            for i in range(r):
                core.append(len(owner))
                owner+=[None]+[(i+h+1)%r]*w[(i+h+1)%r]
            ds={tuple(sorted((core[i],core[(i+h)%r]))) for i in range(r)}
            ds.update(tuple(sorted((i,core[c]))) for i,c in enumerate(owner) if c is not None)
            near={i for i in range(13) if tuple(sorted((i,(i+6)%13))) in ds}
            if any(i not in near and (i-6)%13 not in near for i in range(13)):continue
            short=[i for i in range(13) if tuple(sorted((i,(i+5)%13))) in ds]
            missing=set(range(13))-near
            assert {(i+6)%13 for i in short}==missing
            covered=set((i+j)%13 for i in missing for j in range(6))
            yield w,core,short,len(covered)


def forms(w,core,bits,signs,powers):
    """Return closure and positions, each a sparse sum of signed unit monomials."""
    r=len(w);h=r//2;loc={core[0]:[]};u=(1,0)
    for k in range(r):
        c=k*h%r; P=core[c];Q=core[(c+h)%r];R=core[(c+h+1)%r]
        # u points into c along the preceding star diameter.
        sg,ex=-u[0],u[1]
        for j in range(w[c]+1):
            edge=(R-1-j)%13
            sg*=signs[bits[edge]];ex+=powers[bits[edge]]
            if edge!=Q:loc[edge]=loc[P]+[(sg,ex)]
        assert (R-w[c]-1)%13==Q
        u=(sg,ex)
        if k<r-1:loc[Q]=loc[P]+[u]
        else:closure=loc[P]+[u]
    assert len(loc)==13
    return closure,[tuple(loc[i]) for i in range(13)]


SMALL_TORSION={Poly(cyclotomic_poly(n,T.gens[0]),T.gens[0],domain=QQ)
               for m in range(2,27,2) for n in range(1,m+1) if m%n==0}


@lru_cache(None)
def roots(steps):
    cs=Counter()
    for sg,j in steps:cs[j]+=sg
    f=normpoly(cs)
    assert not f.is_zero
    g=normpoly({-j:v for j,v in cs.items()})
    return tuple(p for p,_ in f.gcd(g).sqf_part().factor_list()[1] if p!=T)


def status(loc,f):
    @lru_cache(None)
    def evaluate(form,sign):
        return sum((sg*powmod(sign*j,f) for sg,j in form),Z).rem(f)
    fw=[evaluate(p,1) for p in loc];bw=[evaluate(p,-1) for p in loc]
    if len(set(fw))<13:return 'coincident'
    vals=set()
    for i,j in combinations(range(13),2):
        vals.add(((fw[i]-fw[j])*(bw[i]-bw[j])).rem(f))
        if len(vals)>=9:return 'nine'
    return 'FEASIBLE'


def run():
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument('--order', type=int)
    args=parser.parse_args()
    overall=Counter()
    for w,core,short,covered in shapes():
        if args.order and len(w)!=args.order:continue
        counts=Counter()
        if covered<13:
            print('partial',w,'covered',covered,flush=True)
        # Also calculate the binary branch on patterns where coverage is incomplete.
        for q in range(7):
            p=13-q
            for B in combinations(range(13),q):
                bits=tuple(int(i in B) for i in range(13))
                if len({bits[(i+5)%13]+bits[(i-1)%13] for i in short})>1:continue
                counts['words']+=1
                if q==0:
                    K,loc=forms(w,core,bits,(1,1),(1,1))
                    f=Poly(cyclotomic_poly(26,T.gens[0]),T.gens[0],domain=QQ)
                    if sum((sg*powmod(j,f) for sg,j in K),Z).rem(f):continue
                    factors=(f,)
                else:
                    signs=(-1,1) if p%2 else (1,-1)
                    K,loc=forms(w,core,bits,signs,(q,-p))
                    factors=roots(tuple(K))
                for f in factors:
                    if q:
                        a=signs[0]*powmod(q,f);b=signs[1]*powmod(-p,f)
                        if a==b or a in [I.rem(f),(-I).rem(f)] or b in [I.rem(f),(-I).rem(f)]:
                            counts['flat/equal']+=1;continue
                        if f in SMALL_TORSION:
                            counts['small torsion']+=1;continue
                    result=status(loc,f)
                    counts[result]+=1
                    if result=='FEASIBLE':print('unresolved',w,bits,f.as_expr(),flush=True)
        print('shape',w,'covered',covered,dict(counts),flush=True);overall.update(counts)
    print('total',dict(overall),flush=True)
    assert overall['FEASIBLE']==0

if __name__=='__main__':run()
