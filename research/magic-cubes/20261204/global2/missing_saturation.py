"""Certify primitivity of each two-point lattice throughout its rational span."""
from math import isqrt
from pathlib import Path
import sys
from sympy import isprime,primerange
from missing_corner import minimum_degree_certificates
from index16_control import triple
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'global'))
from fixed_t_heights import add,multiple


def mod_value(v,p):
    if v.denominator%p==0:
        raise ZeroDivisionError
    return (v.numerator%p)*pow(v.denominator,-1,p)%p


def reduce_basis(p,ell,basis):
    D,P,Q=basis
    try:
        if mod_value(D,p)==0:return None
        u=tuple(mod_value(t,p) for t in P)
        v=tuple(mod_value(t,p) for t in Q)
    except ZeroDivisionError:
        return None
    # This prime has #E(Fp)=p+1 by bijectivity of cubing.
    scale=(p+1)//ell
    return multiple(scale,u,p),multiple(scale,v,p)


def logarithm(P,Q,ell,p):
    if Q is None:return 0
    step=isqrt(ell)+1
    tab={}
    B=None
    for j in range(step):
        tab[B]=j
        B=add(B,P,p)
    back=(B[0],(-B[1])%p) if B else None
    v=Q
    for i in range(step+1):
        j=tab.get(v)
        if j is not None:
            ans=(i*step+j)%ell
            assert multiple(ans,P,p)==Q
            return ans
        v=add(v,back,p)
    raise AssertionError("ell-torsion group was not cyclic")


def ratio(u,v,ell,p):
    return (1,logarithm(u,v,ell,p)) if u is not None else (0,1)


def witnesses(ell,basis):
    first=None
    for j in range(1,601):
        p=j*ell-1
        if p<5 or p%3!=2 or not isprime(p):continue
        reduction=reduce_basis(p,ell,basis)
        if reduction is None:continue
        u,v=reduction
        if u is None and v is None:continue
        if first is None:
            first=p,ratio(u,v,ell,p)
            continue
        a,b=first[1]
        # Is this row independent of the first projective reduction?
        if multiple(b,u,p)!=multiple(a,v,p):
            return first,(p,ratio(u,v,ell,p))
    return None


def main():
    grid,_=triple(10000)
    for axis in (1,2):
        D,P,Q,maxindex,_=minimum_degree_certificates(grid,axis,False)
        missing=[]
        path=Path(__file__).with_name(f"missing_saturation_axis{axis}.tsv")
        count=0
        with path.open("w") as out:
            out.write("ell p1 a1 b1 p2 a2 b2\n")
            for ell in primerange(2,maxindex+1):
                proof=witnesses(ell,(D,P,Q))
                if proof is None:
                    missing.append(ell)
                    continue
                (p,(a,b)),(q,(c,d))=proof
                assert (a*d-b*c)%ell
                print(ell,p,a,b,q,c,d,file=out)
                count+=1
        print("axis",axis,"index bound",maxindex,"primes certified",count,
              "unresolved",missing,flush=True)

if __name__=='__main__':
    main()
