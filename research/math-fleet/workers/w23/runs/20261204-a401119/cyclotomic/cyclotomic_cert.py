import json
import sympy as s
from cyclotomic_obstruction import gcd2,translated
X=s.symbols('X')
cases=[(3133,24),(49981,30),(76627,36),(39321,48),(56797,48)]
def pmul(a,b,p,n):
    out=0
    while b:
        if b&1:out^=a
        b>>=1;a<<=1
        if a>>n:a^=p
    return out
def power(a,d,p,n):
    r=1
    while d:
        if d&1:r=pmul(r,a,p,n)
        a=pmul(a,a,p,n);d>>=1
    return r
def splits(f):
    pol=s.Poly.from_list([int(x) for x in bin(f)[2:]],X,modulus=2)
    tar=s.factor_list(pol)[1]
    return [(sum((int(k)&1)<<i for i,k in enumerate(reversed(z.all_coeffs()))),d) for z,d in tar]
if __name__=='__main__':
    rows=[]
    for g,t in cases:
        h=gcd2((1<<g)^1,translated(g));dg=h.bit_length()-1
        if dg>250:continue
        factors=splits(h)
        P=next((p for p,d in factors if p.bit_length()-1==t),None)
        if P is None:
            print("only lower-degree factors",g,[p.bit_length()-1 for p,d in factors],flush=True);continue
        assert all(d==1 for p,d in factors)
        assert power(2,2**t,P,t)==2 and power(2,g,P,t)==power(3,g,P,t)==1
        # Strong exclusion of GF(4): invert X^4+X modulo P and independently multiply out.
        inv=power(18,2**t-2,P,t)
        assert pmul(18,inv,P,t)==1
        rows.append(dict(g=g,t=t,P=P,red=P^(1<<t),gcd_degree=dg,factor_degrees=[p.bit_length()-1 for p,d in factors],inverse_x4_plus_x=inv))
        print(rows[-1],flush=True)
    open('root_cubic/cyclotomic_field_rows.json','w').write(json.dumps(rows,indent=2)+'\n')
