"""Exact algebra checks, catalog tests at all pole choices, and independent small-box controls."""
import hashlib
import itertools
import json
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import sympy as sy
from exceptional_fibers import enumerate_models

work=Path(__file__).resolve().parent
a,b,c,t=sy.symbols("a b c t")
q=(2*c-b+t)/(b+t)
X=(b-a)*q*q/(a*b)-1/a
H=4*(b-a)*c*(c+t)-a*(b+t)**2
F=lambda a,b,c,x:(1+a*x)*(1+b*x)*(1+c*x)
factor_checks=[
    1+a*X-(b-a)*q*q/b,
    1+b*X-4*(b-a)*(c-b)*(c+t)/(a*(b+t)**2),
    a*b*(b+t)**2*(1+c*X)-(c-b)*H,
    F(a,b,c,X)-(2*(b-a)*q*(c-b)/(a*b*(b+t)**2))**2*(c+t)*H,
    H.subs(c,-t)+a*(b+t)**2,
    sy.discriminant(H,c)-16*b*(b-a)*(a*b+2*a*t+t*t),
]
assert all(sy.cancel(v)==0 for v in factor_checks)
s=sy.symbols('s')
T=2*s*s-1
Af,Bf,Cf=T-1,2*T-1,2*T*T-1
mf=2*T+1
# Both endpoints on the varying family, and the Chebyshev specialization.
family_checks=[
    F(Af,Bf,Cf,1)-(2*T*T)**2,
    F(Af,Bf,Cf,mf)-(4*s*T*T*(2*T-1))**2,
    ((Bf-Af)*((2*Cf-Bf+1)/(Bf+1))**2/(Af*Bf)-1/Af)-mf,
]
assert all(sy.cancel(v)==0 for v in family_checks)

def exact_x(a,b,c,x):
    u=Q(c*x+1,b*x+1)
    return (4*(b-a)*u*(u-1)-a)/(a*b)

def sq(n):
    return isqrt(n)**2==n

old=(work/'prior-models.json').read_bytes()
assert hashlib.sha1(b'blob '+str(len(old)).encode()+b'\0'+old).hexdigest()=='61b22d59cf1900572d4f2afa631f3a21b516c45e'
catalog=json.loads(old)['models']
tests=integral=0;hits=[]
for r in catalog:
    for k in range(3):
        c=r['abc'][k]
        a,b=[n for i,n in enumerate(r['abc']) if i!=k]
        assert a<b
        for x in r['x']:
            assert sq(F(a,b,c,x))
            m=exact_x(a,b,c,x)
            tests+=1
            if m.denominator>1 or m<=0:
                continue
            integral+=1
            if sq(F(a,b,c,m.numerator)):
                hits.append(dict(a=a,b=b,c=c,anchor=x,additional=m.numerator,already_known=m in r['x']))

# Brute force in the original input variables, restricted to the exact same integer-u window.
brute=[]
for a,b,c in itertools.combinations(range(1,151),3):
    if a>6:continue
    for x in range(1,8):
        u=Q(c*x+1,b*x+1)
        if u.denominator!=1 or not 1<u<=80 or not sq(F(a,b,c,x)):continue
        m=exact_x(a,b,c,x)
        if m.denominator==1 and m>0 and m!=x and sq(F(a,b,c,m.numerator)):
            brute.append((a,b,c,x,m.numerator))
control=enumerate_models(6,7,80)
inverse=[(r['a'],r['b'],r['c'],r['x'],r['chebyshev']) for r in control['hits'] if r['c']<=150]
assert sorted(inverse)==sorted(brute)
report=dict(symbolic_factor_identities=len(factor_checks),symbolic_family_identities=len(family_checks),catalog_blob='61b22d59cf1900572d4f2afa631f3a21b516c45e',models=len(catalog),catalog_tests=tests,positive_integral_candidates=integral,catalog_hits=hits,small_inverse_direct_agrees=True,control_hits=brute,complete_bounds="original control a<=6,x<=7,u<=80,c<=150; earlier 210 catalog models at their recorded anchors and three coefficient orientations")
print(json.dumps(report,indent=2))
