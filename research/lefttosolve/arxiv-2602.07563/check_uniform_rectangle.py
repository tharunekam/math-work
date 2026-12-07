"""Exact checks of the centered count recursion against the original matching triangle."""
from fractions import Fraction as F
from math import comb
from pathlib import Path
import json
import sympy as s

def reduce(x):
    return s.cancel(x.expand(complex=True))

def check(k, m, n, u):
    u = s.sympify(u)
    z = m*n*u/k
    b = n-k
    qprev = [s.S.One]
    tprev = [s.S.One]
    prevp = None
    prevL = [s.S.One]
    ref = s.S.One
    identities = 0
    for j in range(1,k+1):
        a = s.Rational(n*j,k*(b+j))
        x = 1-a*u
        ref *= s.Rational(m-j,m)/x
        p = reduce((b+j)/(m*n*u/k-b-j))
        oldp = p if prevp is None else prevp
        shifted = [reduce(sum(comb(l,r)*(oldp-p)**(l-r)*tprev[r]
                             for r in range(min(l,len(tprev)-1)+1))) for l in range(j+1)]
        q = [s.S.One]
        t = [s.S.One]
        for d in range(1,j+1):
            y = s.Rational(d,j)
            den = (1-y)*x + y*(1-s.Rational(j,m))
            qp = 0 if d == j else qprev[d]
            q.append(reduce(((1-y)*x*qp+s.Rational(d,m)*q[-1])/den))
            t.append(reduce((x/den)*((1-y)*shifted[d]-y*p*shifted[d-1])))
            assert t[-1] == reduce(sum(comb(d,l)*(-p)**(d-l)*q[l] for l in range(d+1)))
            identities += 1
        row=[]
        tau=z/(b+j)
        for h in range(j):
            c=m-h
            before = 0 if h==0 else row[-1]
            prevlow=0 if h==0 else prevL[h-1]
            row.append(reduce((prevL[h]+c*prevlow+c*(j-h+1)*tau*before)/(c-(j-h)*tau)))
        row.append(reduce(prevL[-1]+tau*row[-1]))
        qprev,tprev,prevp,prevL = q,t,p,row
    assert reduce(ref*sum(comb(k,d)*qprev[d] for d in range(k+1))-prevL[-1]) == 0
    return identities

if __name__ == '__main__':
    params=[(k,m,n) for k in range(2,8) for n in (k,k+1,2*k,7*k)
            for m in (10*k*k,3*k+1)]
    us=[s.Rational(2,3),s.I*4/5,(9+2*s.I)/10,(-2+s.I)/4]
    checked=sum(check(k,m,n,u) for k,m,n in params for u in us)
    assert (1+F(15,7))*F(30,19)+F(600,361) < F(20,3)
    assert (1+F(20,9))*F(60,37)+F(2400,1369)<7
    result={'board_shapes':len(params),'rational_parameters_per_board':len(us),
            'centered_moment_identities':checked,'original_triangle_endpoints':len(params)*len(us),
            'test_range':'ranks 2 through 7, shorter dimension k,k+1,2k,7k, and both sides of cutoff',
            'constant_k_ge_3':str((1+F(15,7))*F(30,19)+F(600,361)),
            'constant_k_eq_2':str((1+F(20,9))*F(60,37)+F(2400,1369))}
    print(json.dumps(result,indent=2))
