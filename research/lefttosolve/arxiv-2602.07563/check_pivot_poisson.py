"""Independent integration of the physical z*=m+n-k Poisson transport.

The general-mark check freezes positive integer a=m-k and b=n-k, then
keeps w symbolic. The integrated Poisson product is compared to the
original backward physical event queue, without using its reverse row.
"""
import itertools
import sympy as sp

w = sp.symbols("w")


def original(k, a, b):
    m=a+k
    z=a+b+k+w
    future={d:sp.S.One for d in range(k+1)}
    for s in range(k,0,-1):
        row={s:future[s]}
        for d in range(s-1,-1,-1):
            pivot=(m-d)*(b+s)-(s-d)*z
            row[d]=sp.cancel((b+s)*((m-s)*future[d]+(s-d)*row[d+1])/pivot)
        future=row
    return sp.factor(future[0])


def independent_poisson(k, a, b):
    z=a+b+k+w
    factors=[]
    for i in range(1,k+1):
        terms=[(sp.S.One,tuple([-sp.S.One]*i+[sp.S.Zero]*(k-i)))]
        for j in range(i):
            coefficient=z/(a+j+w)
            later=[w/(a+h) for h in range(j+1,i)]
            for sign,power in [(1,w/(a+j)),(-1,-sp.S.One)]:
                terms.append((sign*coefficient,tuple([-sp.S.One]*j+[power]+later+[sp.S.Zero]*(k-i))))
        factors.append(terms)
    combined={}
    for choice in itertools.product(*factors):
        exponents=tuple(map(sum,zip(*(item[1] for item in choice))))
        combined[exponents]=combined.get(exponents,0)+sp.prod(item[0] for item in choice)
    # Independent gaps X_h~Exp(b); E exp(c X_h) = b/(b-c).
    integrals=[sp.cancel(c*sp.prod(b/(b-e) for e in exp)) for exp,c in combined.items()]
    return sp.factor(sp.rf(b+1,k)*sum(integrals)/b**k)


def verify(k,a,b):
    expected=original(k,a,b)
    got=independent_poisson(k,a,b)
    assert sp.cancel(got-expected)==0
    assert expected.subs(w,-a-b-k)==1
    print("symbolic w, k,a,b",k,a,b,"matched; normalized F(0)=1",flush=True)

if __name__ == "__main__":
    for board in [(2,1,3),(2,2,2),(3,1,2),(3,3,3),(3,2,4)]:
        verify(*board)
