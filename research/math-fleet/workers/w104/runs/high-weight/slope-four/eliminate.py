"""Symbolic trace resultants for inverse-restriction slopes, in characteristic two."""
import argparse
import json
from sympy import GF
from sympy.polys.rings import ring


def mask(coeff):
    return [j for j in range(coeff.bit_length()) if coeff>>j&1]


def submasks(number):
    s=number
    while True:
        yield s
        if not s:return
        s=(s-1)&number


def eliminate(a):
    denominator=a+2
    R,z,t,b=ring("z,t,b",GF(2))
    H=[0,2]
    for j in range(2,denominator+1):
        H.append((H[-1]^H[-2])<<1)
    P=t**2+t
    def branch(v,r):
        f=r*v**denominator
        for i in submasks(a):
            for j in mask(H[i+2]):
                f+=t**i*v**(denominator-j)
        return f
    f=branch(z,b)
    g=branch(z+P,b+1)
    result=f.resultant(g)
    groups={}
    for (j,k),coef in result.items():
        if coef:groups[j]=groups.get(j,0)^(1<<k)
    shift=min(groups)
    coeffs={}
    for j,coef in groups.items():
        n=0
        while coef:
            degree=coef.bit_length()-1
            assert degree%2==0,"coefficient is not invariant under b+1"
            h=degree//2;n^=1<<h
            for s in submasks(h):coef^=1<<(h+s)
        coeffs[j-shift]=mask(n)
    return {"a":a,"slope":a+1,"removed_t_power":shift,"degree_in_t":max(coeffs),
            "nonzero_powers_of_b_squared_plus_b_by_t_degree":dict(sorted(coeffs.items()))}


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("a",nargs="+",type=int)
    args=parser.parse_args()
    for a in args.a:
        data=eliminate(a)
        print(json.dumps(data,sort_keys=False),flush=True)
