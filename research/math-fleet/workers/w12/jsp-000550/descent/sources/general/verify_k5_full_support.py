"""Check auxiliary-polynomial certificates by direct bivariate ideal division.

This verifier uses no algebra system or formal root-series computation.
"""
from fractions import Fraction
from itertools import product
from math import comb, lcm
from pathlib import Path
import json

PATH=Path(__file__).with_name('k5_full_support.json')
ROOTS=range(-2,3)
A_B=((1,2),(1,3),(1,4),(1,6),(1,12),(2,3),(3,4))
F=(0,4,0,-5,0,1)
S=11


def shifted(co,z):
    return [sum(v*comb(i,j)*z**(i-j) for i,v in enumerate(co) if i>=j)
            for j in range(len(co))]


def elide_jets(kk,a,b,c,e):
    # Variables t=X-c and v=Y-e. Subtract B*multiplier in increasing total
    # degree, and decreasing v-degree at each total degree.
    p={}
    for h,co in enumerate(kk):
        for i,w in enumerate(co):
            for j in range(h+1):
                if i+j<S:
                    p[i,j]=p.get((i,j),0)+w*comb(h,j)*e**(h-j)
    bpoly={(0,j):v*a for j,v in enumerate(shifted(F,e)) if j and v}
    bpoly.update({(j,0):-v*b for j,v in enumerate(shifted(F,c)) if j and v})
    pivot=bpoly[0,1]
    den=1
    for deg in range(S):
        for j in reversed(range(1,deg+1)):
            i=deg-j
            coeff=Fraction(p.get((i,j),0),pivot)
            if not coeff:
                continue
            den=lcm(den,coeff.denominator)
            for (i2,j2),v in bpoly.items():
                ex=(i+i2,j-1+j2)
                if sum(ex)<S:
                    p[ex]=p.get(ex,0)-coeff*v
            assert not p[i,j]
        assert not p.get((deg,0),0)
    assert all(not w for w in p.values())
    return den


def height(kk,c):
    # Independently recover the full polynomial in X,Y by repeated
    # multiplication by one linear factor at a time.
    big=[]
    for v,col in enumerate(kk):
        out=shifted(col,-c)
        for _ in range(S):
            for e in ROOTS:
                if e!=c:
                    out=[u-e*w for u,w in zip([0]+out,out+[0])]
        assert len(out)+v-1<=54
        big.extend(out)
    val=max(map(abs,big))
    assert val>0
    return val


def main():
    data=json.loads(PATH.read_text())
    entries=data['records']
    assert len(entries)==175
    assert {(r['a'],r['b'],r['c'],r['d']) for r in entries} == {
        (a,b,c,d) for a,b in A_B for c,d in product(ROOTS,repeat=2)}
    all_heights=[]
    all_den=[]
    for row in entries:
        a,b,c,d=(row[j] for j in ('a','b','c','d'))
        kk=row['k_polynomial_coefficients_v_then_t']
        assert len(kk)==5 and all(len(col)==S-v for v,col in enumerate(kk))
        h=height(kk,c)
        assert h==row['polynomial_height']
        den=lcm(*(elide_jets(kk,a,b,c,e) for e in ROOTS if e!=d))
        assert (24*a)**55 % den==0
        all_heights.append(h)
        all_den.append(den)
    receipt=dict(cases=len(entries),checked_other_branch_jets=4*len(entries),
                 maximum_auxiliary_height=max(all_heights),maximum_height_digits=len(str(max(all_heights))),
                 maximum_common_jet_denominator=max(all_den),
                 maximum_common_jet_denominator_digits=len(str(max(all_den))))
    print(receipt)
    Path(__file__).with_suffix('.json').write_text(json.dumps(receipt,indent=2)+'\n')


if __name__=='__main__':
    main()
