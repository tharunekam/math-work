"""Exact exceptional off-circle pins at orders twelve and thirty."""
from itertools import combinations
from sympy import Poly,QQ,cyclotomic_poly,symbols,together
z=symbols("z")
def screen(m,coeffs,branches):
 M=Poly(cyclotomic_poly(2*m,z),z,domain=QQ)
 one=Poly(1,z,domain=QQ); zero=0*one
 def mon(i):return Poly(z**(i%(2*m)),z,domain=QQ).rem(M)
 def mul(a,b):return (a*b).rem(M)
 def adj(a):return sum((c*mon(-i) for (i,),c in a.terms()),zero)
 def norm(a):return mul(a,adj(a))
 def T(j):return mon(j)+mon(-j)
 k=len(coeffs)-1
 p=sum((a*(z+1/z)**(k-i) for i,a in enumerate(coeffs)),0)
 assert Poly((z**k*p).expand(),z,domain=QQ)==M
 arc=[mon(2*j) for j in range(7)]
 old=[norm(one-arc[j]) for j in range(1,7)]
 for q,wild,ia,ib in branches:
    use=sorted(set(abs(2*j-q) for j in range(7))-{wild})
    den=T(use[0])-T(use[1])
    r=mul(old[ib-1]-old[ia-1],den.invert(M))
    pin=mul(r,mon(q))
    collinear=[]
    for i,j in combinations(range(7),2):
        delta=mul(arc[i]-pin,adj(arc[j]-pin))
        if delta==adj(delta):collinear.append((i,j))
    print("order",m,"axis",q,"wild",wild,"collinear anchor pairs",collinear)
    if m==12:
        assert collinear
        continue
    assert q==6
    pal=set(old)|{norm(pin-t) for t in arc}
    assert len(pal)==7
    outside=[j for j in range(7,m) if all(norm(mon(2*j)-t) in pal for t in arc)]
    print("further circular grid pins",outside)
    assert not outside
if __name__=="__main__":
 screen(12,[1,0,-4,0,1],[(5,5,1,2),(5,7,2,3)])
 screen(30,[1,0,-7,0,14,0,-8,0,1],[(6,2,3,4)])
