"""Exact independent checks of the two all-rank Laurent coefficients.

Build the primitive physical recurrence numerator by normalized live pivots;
evaluate at the poles and divide only by the nonvanishing spectral factors.
"""
from fractions import Fraction as F
from math import factorial,prod
from pathlib import Path
import hashlib,json,sys
here=Path(__file__).resolve().parent
d=next(x for x in [here.parent/'circle-family',here.parent/'wastlund-circle-family'] if (x/'independent_anchor_schur.py').is_file())
sys.path.insert(0,str(d));from independent_anchor_schur import numerator
def ev(p,x):
    v=0
    for a in reversed(p):v=x*v+a
    return v
def H(q):
    v=F(1)
    for t in range(1,q):v=(t*v+1)/F(q-t,q)
    return q*v+1
def run(last=20):
    cert=[]
    for k in range(3,last+1):
        m=k+1;t=k-2
        p=numerator(k,m,k)
        poles=[1+F(s*(1+b),m*(k-s-b)) for s in range(1,k) for b in range(k-s)]
        a=1+F(1,m*(k-1));b=1+F(2,m*(k-2))
        assert sorted(poles)[:3]==[a,b,b] and poles.count(a)==1 and poles.count(b)==2
        def coeff(u):
            return ev(p,u)/p[0]/prod(1-u/s for s in poles if u!=s)
        first=F(factorial(k-1))*F(k-1,k+1)**(k-1)
        second=F(factorial(k),k+1)*F(k-2,k*(k+1))**(k-2)*(k-1)**(k-3)
        assert coeff(a)==first>0 and coeff(b)==second>0 and ev(p,a)>0>ev(p,b)
        assert H(t)==(1+t)**t and H(t+1)==(2+t)**(1+t)
        # Cross-check the closed maximal-path telescoping formula using
        # its raw probabilities and state denominators.
        for j,u in [(1,a),(2,b)]:
            w=prod(F(s*(s-1),m)*(F(s-1,s)**(k-s))/(s+k-s-u*m*(k-s)/F(m-s))
                   for s in range(j+1,k+1))
            assert w==F(factorial(k)*j**(k-j-1),factorial(j-1))*F(k-j,k*m)**(k-j)
        cert.append({'k':k,'first_pole':str(a),'second_pole':str(b),'first_simple_leading':str(first),
                     'second_double_leading':str(second),'primitive_numerator_sha256':
                     hashlib.sha256(' '.join(map(str,p)).encode()).hexdigest()})
        print(k,'both exact original Laurent identities',flush=True)
    (here/'FIRST_TWO_POLES_CHECK.json').write_text(json.dumps(cert,indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]) if len(sys.argv)>1 else 20)
