"""Independent exact-order check using division-polynomial recurrences and SymPy."""
from math import isqrt
import json
from sympy import Poly,Symbol
C=Symbol('c')

def divisor_equations(a,b,x):
    c=Poly(C,C,domain='ZZ')
    k=a*b*c;t=a*b+(a+b)*c;s=a+b+c;X=k*x
    b2=4*t;b4=2*k*s;b6=4*k**2;b8=4*t*k**2-(k*s)**2
    T=4*X**3+b2*X**2+2*b4*X+b6
    f3=3*X**4+b2*X**3+3*b4*X**2+3*b6*X+b8
    f4=2*X**6+b2*X**5+5*b4*X**4+10*b6*X**3+10*b8*X**2+(b2*b8-b4*b6)*X+b4*b8-b6**2
    f5=f4*T**2-f3**3
    f6=f5-f4**2
    yield 6,f6
    yield 8,f3**3*f6-f5**2

def run():
    n=0;roots=[]
    for a in range(1,7):
        for b in range(a+1,100):
            for x in range(1,5):
                h=a*b*x-b-2*a
                if h>0 and h*h>=16*a*b:continue
                n+=1
                for o,f in divisor_equations(a,b,x):
                    assert not f.is_zero
                    for z in f.ground_roots():
                        if z.is_Integer and z>b:
                            c=int(z)
                            w=(a*x+1)*(b*x+1)*(c*x+1)
                            if isqrt(w)**2==w:roots.append([a,b,c,x,isqrt(w),o])
    return {'independent_method':'division polynomials on the monic model, exact factorization in Q[c]','abx_cases':n,'positive_integer_hits':roots}
if __name__=='__main__': print(json.dumps(run(),indent=2))
