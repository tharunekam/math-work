"""Validate the uniform arithmetic bounds on each new curve, including dimension seven."""
import json,math,sys
from fractions import Fraction
from pathlib import Path
from sympy import factorint
from census_height import torsion_bound

def checked(row):
    a,b,c=row['abc'];r=row['rank']
    assert 0<a<b<c and row['lower']==row['upper']==r and len(row['reduced'])==r and 1<=r<=7
    u,v,w=a*b,a*c,b*c
    assert 4*10**16>w-u>0
    delta=16*((v-u)*(w-v)*(w-u))**2
    fs={int(p):int(e)for p,e in factorint(delta).items()}
    assert math.prod(p**e for p,e in fs.items())==delta
    assert all(all(p%j for j in range(2,math.isqrt(p)+1)) for p in fs)
    F=math.prod(p**(e%12)for p,e in fs.items());R=math.prod(p for p,e in fs.items()if e%12)
    assert F>=3 and delta<R**5
    d=u+v+w;e=u*v+u*w+v*w;f=u*v*w
    assert max(1+2*e+8*f+abs(e*e-4*d*f),4*(1+d+e+f))<10**40
    for X,Y in row['reduced']:
        x,y=Fraction(X),Fraction(Y)
        assert max(abs(x.numerator),x.denominator)<10**22
        assert y*y==(x+u)*(x+v)*(x+w)
    short=9**6*(delta//16);A=81*e-27*d*d
    log=lambda z:3*len(str(z))
    c1=11*(math.isqrt(short)+1)*(8+log(short))**4
    c2=10**4*max(16*A*A,256*short)
    assert 5*10**64*c1*log(c1)*(c1+log(c2)) < 10**200
    return dict(abc=row['abc'],rank=r,points=row['reduced'],good_primes=torsion_bound((u,v,w)),delta_factors=sorted(fs.items()))

if __name__=='__main__':
    rows=[checked(json.loads(Path(f).read_text()))for f in sys.argv[2:]]
    Path(sys.argv[1]).write_text(json.dumps(rows,separators=(',',':'))+'\n')
