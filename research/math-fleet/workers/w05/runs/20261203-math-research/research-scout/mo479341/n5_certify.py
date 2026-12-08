"""Short specialization certificates for irreducibility of four rational blocks."""
import itertools,json
from fractions import Fraction
from pathlib import Path
import sympy as sp
D=Path(__file__).parent
w=sp.symbols('w')
out=[]
for file in sorted(D.glob('*-det.json')):
    terms=[(a,Fraction(c)) for a,c in json.loads(file.read_text())]
    degree=max(a[3] for a,c in terms)
    top=[(a,c) for a,c in terms if a[3]==degree]
    assert len(top)==1 and top[0][0]==[0,0,0,degree]
    lead=top[0][1]
    candidates=itertools.product((0,1,-1,2,-2,3),repeat=3)
    for t in candidates:
        coeff=[0]*(degree+1)
        for (a,b,c,d),v in terms:coeff[d]+=v*t[0]**a*t[1]**b*t[2]**c
        assert all(c.denominator==1 for c in coeff)
        for p in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97):
            if lead.numerator%p==0:continue
            f=sp.Poly.from_list(list(reversed([int(c) for c in coeff])),w,modulus=p).monic()
            if f.is_irreducible:break
        else:continue
        xs=sp.Poly(w,w,modulus=p)
        h=xs
        checks={}
        for i in range(1,degree+1):
            h=(h**p).rem(f)
            if i in [degree//r for r in sp.factorint(degree)]:
                g=sp.gcd(h-xs,f)
                assert g.degree()==0
                checks[str(i)]=[int(a)%p for a in (h-xs).rem(f).all_coeffs()]
        assert (h-xs).rem(f).is_zero
        item=dict(block=file.stem.split('-')[0],power_sum_degree=5*degree,w_degree=degree,
                  leading_coefficient=str(lead),specialize_p2_p3_p4=t,prime=p,
                  monic_coefficients_high_first=[int(a)%p for a in f.all_coeffs()],
                  frobenius_gcd_remainders_high_first=checks)
        print(item,flush=True);out.append(item);break
    else:raise RuntimeError(file)
(D/'irreducible-certificates.json').write_text(json.dumps(out,indent=2)+'\n')
