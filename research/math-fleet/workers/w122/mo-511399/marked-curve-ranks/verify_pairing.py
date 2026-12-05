"""Independent integer replay of both tangent/Hilbert-symbol pairing certificates."""
from fractions import Fraction as Q
from math import gcd,prod
from sympy import factorint
import json

def at(n,p):
    assert n!=0;v=0
    while n%p==0:n//=p;v+=1
    return v,n

def bit(a,b,p):
    s,A=at(a,p);t,B=at(b,p)
    if p==2:
        unit={1:(0,0),3:(1,1),5:(0,1),7:(1,0)}
        nA,fA=unit[A%8];nB,fB=unit[B%8]
        return (nA*nB+s*fB+t*fA)%2
    squares_a=pow(A%p,(p-1)//2,p)==1;squares_b=pow(B%p,(p-1)//2,p)==1
    return ((s*t if p%4==3 else 0)+s*int(not squares_b)+t*int(not squares_a))%2

def replay():
    classes=json.load(open('selmer-cover-cases.json'));n=0
    for r in json.load(open('cassels-receipts.json')):
        abc=r['abc'];a,b,c=abc;e=(-a*b,-a*c,-b*c);d,dd=r['classes']
        assert min(dd)>0 and [abc,1,d] in classes and [abc,2,dd] in classes
        for i,(sol,L) in enumerate(zip(r['conic_points'],r['lines'])):
            j=(i+1)%3;k=(i+2)%3;T,V,W=sol
            assert any(sol) and (e[j]-e[k])*T*T+d[j]*V*V-d[k]*W*W==0
            coeff=[(e[j]-e[k])*T,0,0,0];coeff[j+1]=d[j]*V;coeff[k+1]=-d[k]*W
            assert [u//gcd(*coeff) for u in coeff]==L and gcd(*L)==1
        assert {v['p'] for v in r['local']}=={2}|set(factorint(abs(prod(e[i]-e[(i+1)%3] for i in range(3))*prod(d)*prod(dd))))
        total=0
        for rec in r['local']:
            p=rec['p'];N=rec['precision'];m=p**N;P=rec['local_point'];q=rec['q'];M=rec['scale'];X=rec['n'];C=int(p==2)
            assert P[0]==q*M
            values=[sum(a*b for a,b in zip(L,P))%m for L in r['lines']]
            assert values==rec['tangents'] and all(values)
            h=max(at(w,p)[0]+(3 if p==2 else 1) for w in values)
            for ei,di,up in zip(e,d,P[1:]):
                rad=Q((X-ei*q*q)*M*M,di);assert rad.denominator==1
                z,U=at(rad.numerator,p)
                assert z%2==0 and (U%8==1 if p==2 else pow(U%p,(p-1)//2,p)==1)
                if up%p**h==0:
                    assert z>=2*h;continue
                v,_=at(up,p);error=up*up-rad.numerator
                if error:
                    t=at(error,p)[0]
                    assert t>=max(2*(v+C)+1,h+v+C),(p,h,up,v,z,t)
            bits=[bit(l,k,p) for l,k in zip(values,dd)]
            assert bits==rec['bits'];total+=sum(bits);n+=1
        assert total%2==r['global_bit']==1;print(abc,'Cassels pairing = -1')
    print(n,'finite-place tangent evaluations certified by exact Hensel lift inequalities')
if __name__=='__main__':replay()
