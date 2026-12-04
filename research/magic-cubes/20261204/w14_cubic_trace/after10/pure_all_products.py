"""Separate every unordered lower-root product on the proven coefficient disk."""
from itertools import combinations_with_replacement
from sympy import isprime
from picard_corner_search import add,mul

def run():
    p=2**61-1;t=11
    assert isprime(p)
    D=(27*t**6+1)*pow(4,-1,p)%p
    inv=lambda a:pow(a%p,-1,p)
    L=(3*t**3-1)*inv(2)%p;U=(3*t**3+1)*inv(2)%p
    l=(1-9*t**3)*inv(6*t)%p;u=(1+9*t**3)*inv(6*t)%p
    def pair(x,y):
        assert (y**3-x**3)%p==D
        return 12*D*inv(y-x)%p,36*D*(x+y)*inv(y-x)%p
    P=pair(L,U);Q=pair(l,u)
    idx=[(a,b) for a in range(-18,19) for b in range(-18,19) if 0<a*a+b*b<=342]
    first={a:mul(a,P,p) for a in range(-18,19)}
    second={b:mul(b,Q,p) for b in range(-18,19)}
    v={}
    for a,b in idx:
        R=add(first[a],second[b],p)
        assert R is not None and R[0]!=0
        v[a,b]=(R[1]-36*D)*inv(6*R[0])%p
        assert v[a,b]!=0
    seen={};clashes=0
    for x,y in combinations_with_replacement(idx,2):
        z=v[x]*v[y]%p
        if z in seen:
            clashes+=1;print('collision',x,y,seen[z],flush=True)
        seen[z]=(x,y)
    print('specialization prime',p,'t',t,'nonzero index vectors',len(idx),'distinct products',len(seen),'collisions',clashes)
    assert not clashes
if __name__=='__main__':run()
