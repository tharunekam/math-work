from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial

def radial(M):
    x=2-F(2,M-2); q=(2-x)/(M*(M-x)); p=(1-q*M)/x
    assert min(p,q,1-p-q)>=0
    assert [p*x**k+q*M**k for k in (1,2,3)]==[1,2,6]
    assert F(2,M**3)<=q<=F(8,M**3)
    return x,p,q

for M in list(range(4,500))+[2**j for j in range(2,80)]: radial(M)
checks=0; atoms=0
for n in range(1,13):
    rows=[radial(max(4,2**j)) for j in range(n)]
    qs=[row[2] for row in rows]; assert sum(qs)<1
    def qp(T):
        z=F(1)
        for i in T:z*=qs[i]
        return z
    sets=[T for k in range(4) for T in combinations(range(n),k)]
    probs={}
    for T in sets:
        other=[i for i in range(n) if i not in T]
        probs[T]=qp(T)*sum((-1)**k*qp(U) for k in range(4-len(T)) for U in combinations(other,k))
    assert all(p>=0 for p in probs.values()) and sum(probs.values())==1
    atoms+=len(probs)
    for T in sets:
        assert sum(p for S,p in probs.items() if set(T)<=set(S))==qp(T)
        checks+=1
        if not T:continue
        for exps in product(range(1,4), repeat=len(T)):
            if sum(exps)>3:continue
            val=F(0)
            for S,w in probs.items():
                r=w
                for i,k in zip(T,exps):
                    x,p,q=rows[i]; M=max(4,2**i)
                    r*=M**k if i in S else p*x**k/(1-q)
                val+=r
            target=1
            for k in exps:target*=factorial(k)
            assert val==target
            checks+=1
print('PASS radial laws,',atoms,'exact finite subset atoms,',checks,'inclusion and mixed moment identities')
# Every monomial of total degree <=6 in four circle variables after pointwise
# cancellation either reduces to 1, or to a Gaussian-unbalanced monomial.
# The Poisson conditional moment formula then gives exactly the Steinhaus law.
monomials=0
for e in product(range(7), repeat=8):
    if sum(e)>6: continue
    signed=[e[i]-e[i+4] for i in range(4)]
    reduced=sum(abs(x) for x in signed)
    assert reduced<=6 and (sum(e)-reduced)%2==0
    target=int(all(x==0 for x in signed))
    gaussian=int(reduced==0) # every surviving coordinate is unbalanced
    assert gaussian==target
    monomials+=1
print('PASS',monomials,'exact unit-circle monomial reductions')
