"""All mixed partners at the square anchor for selected negative Pell fibers."""
from math import isqrt
import sympy as s
import json
def check(r):
    X=r*r-1; c=r*r+1; rows=[]
    for d in s.divisors(r*X):
        for D in [int(d),-int(d)]:
            t=D-1
            if t*t%c: continue
            y=t*t//c-1
            if y<=0 or X==y: continue
            z=r+r*X//D
            if (z*z-1)%X: continue
            b=(z*z-1)//X
            if b<=1 or b==c:continue
            assert 1+b*X==z*z
            yy=[]
            for x in [y,X]:
                F=(1+x)*(1+b*x)*(1+c*x); h=isqrt(F)
                assert h*h==F
                yy.append(h)
            rows.append({'b':b,'c':c,'xs':[y,X],'ys':yy,'r':r,'t':t,'s':z})
    return rows
def main():
    r,u=1,1
    out=[]
    for i in range(1,11):
        r,u=3*r+4*u,2*r+3*u
        assert r*r+1==2*u*u
        rows=check(r)
        out.append({'i':i,'r':r,'u':u,'rows':rows,'divisor_count':int(s.divisor_count(r*(r*r-1)))})
    print(json.dumps(out,indent=2))
if __name__=='__main__': main()
