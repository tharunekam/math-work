"""Compare the corner normalization to the independent physical queue over Gaussian rationals."""
from functools import cache
from math import factorial, prod
from sympy.polys.domains import QQ, QQ_I as F


def compare(k, a, b, t):
    one, zero = F(1), F(0)
    m, n = k+a, k+b
    u = one-t/k**2
    def pivot(s, d):
        return (m-d)-F(m*n)*(s-d)*u/(k*(b+s))
    @cache
    def literal(s, q):
        if s == k and q == 0:
            return one
        h = m-s
        next_birth = literal(s+1,q+1) if s < k else one
        next_death = q*literal(s,q-1) if q else zero
        return (h*next_birth+next_death)/pivot(s,s-q)
    def normalized_edge(a, b):
        m,n=k+a,k+b
        def ell(s,d):
            return (m-d)-F(m*n)*(s-d)*u/(k*(b+s))
        @cache
        def y(s,d):
            if not d:
                return one
            if d>s:
                return zero
            C=F(s-d+1)*ell(k,d-1)/(k-d+1)
            return (ell(s,0)*y(s-1,d)+C*y(s,d-1))/ell(s,d)
        w=one-F(m)*u/k
        term=one
        tail=[one]
        for j in range(1,k+1):
            term *= (a+(j-1)*w)/j
            tail.append(tail[-1]+term)
        return F(k)**k/m**k*sum((y(k-1,d)*tail[k-d] for d in range(k)),zero)
    jref=prod((F(m)/pivot(s,0) for s in range(1,k)),start=one)
    jref*=prod((F(m-d)/pivot(k,d) for d in range(k)),start=one)
    answer=normalized_edge(a,b)
    assert literal(1,1) == F(factorial(k))*jref*answer/k**k
    assert normalized_edge(b,a) == answer


if __name__ == "__main__":
    total=0
    marks=[F(QQ(1,2)), F(QQ(-1,7)), F(QQ(2,3),QQ(5,9)), F(0,QQ(3,5))]
    for k in range(2,10):
        for a in range(4):
            for b in range(4):
                for t in marks:
                    compare(k,a,b,t)
                    total+=1
    print(f"{total} exact Gaussian-rational corner sums equal original matching transforms")
    print(f"{total} independent exact transposition equalities, {total//2} nonreal marks")
