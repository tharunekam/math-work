"""Exact minimax certificate for the three higher Vega constructions over Q(sqrt(5))."""
from dataclasses import dataclass
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
from verify_sharp_triangle_rule import Polynomial as P, variable


@dataclass(frozen=True)
class S:
    x: F = F(0)
    y: F = F(0)

    def __add__(self, z):
        z = as_s(z)
        return S(self.x+z.x,self.y+z.y)

    __radd__ = __add__

    def __neg__(self):
        return S(-self.x,-self.y)

    def __sub__(self, z):
        return self + (-as_s(z))

    def __rsub__(self, z):
        return as_s(z) - self

    def __mul__(self, z):
        z = as_s(z)
        return S(self.x*z.x+5*self.y*z.y,self.x*z.y+self.y*z.x)

    __rmul__ = __mul__

    def __truediv__(self, z):
        z = as_s(z)
        den = z.x*z.x-5*z.y*z.y
        return self * S(F(z.x,den),F(-z.y,den))

    def sign(self):
        x,y = self.x,self.y
        sgn = lambda v: int(v>0)-int(v<0)
        if x == 0 or y == 0 or (x>0)==(y>0):
            return sgn(x) or sgn(y)
        return sgn(x)*sgn(x*x-5*y*y)

    def __lt__(self,z):
        return (self-as_s(z)).sign()<0

    def __le__(self,z):
        return (self-as_s(z)).sign()<=0

    def __gt__(self,z):
        return (self-as_s(z)).sign()>0

    def __ge__(self,z):
        return (self-as_s(z)).sign()>=0

    def pair(self):
        if self.x.denominator==self.y.denominator==1:
            return [int(self.x),int(self.y)]
        return [str(self.x),str(self.y)]


def as_s(z):
    return z if isinstance(z,S) else S(F(z))


class Q:
    """Pair of ordinary sparse polynomials, representing X + sqrt(5)*Y."""
    def __init__(self,x=0,y=0):
        if isinstance(x,Q):
            self.x,self.y=x.x,x.y
        elif isinstance(x,S):
            self.x,self.y=P(x.x),P(x.y)
        else:
            self.x,self.y=P(x),P(y)

    def __add__(self,z):
        z=Q(z)
        return Q(self.x+z.x,self.y+z.y)

    __radd__=__add__

    def __neg__(self):
        return Q(-self.x,-self.y)

    def __sub__(self,z):
        return self+(-Q(z))

    def __rsub__(self,z):
        return Q(z)-self

    def __mul__(self,z):
        z=Q(z)
        return Q(self.x*z.x+5*self.y*z.y,self.x*z.y+self.y*z.x)

    __rmul__=__mul__

    def __truediv__(self,z):
        return self*Q(as_s(1)/z)

    def __eq__(self,z):
        z=Q(z)
        return self.x==z.x and self.y==z.y

    def term(self,e):
        return S(self.x.get(e,F(0)),self.y.get(e,F(0)))


ROOT5=S(0,1)
COST=(3-ROOT5)/40
RADIUS=2*(as_s(F(1,50))-COST)
FACTOR=30+10*ROOT5
k,a,d,v=(Q(variable(j)) for j in range(4))
index=3+k


def switch(i,A,D,root):
    return (9*i-5)*A/16+(3*i-2)*D*(root-2)/4


def controls(i,A,B,D):
    core=(3*i-1)*A+(9*i-7)*D
    mass=core+8*B+(18*i-12)*D
    c=A+3*D; h=B+(3*i-2)*D; l=B+(3*i-3)*D; x=B+D
    r=((i-1)*A+(9*i-7)*D)/2
    m=h*(r+2*B)
    t=x*x+2*l*x+r*r/2+(c/2-2*D)*r+c*c/8
    p=c*c*i*i/8-(i-1)*c*D+h*core/2
    return mass,(m,t,p)


def margin(arm,b):
    mass,upper=controls(index,a,b,d)
    return mass*mass-Q(FACTOR)*upper[arm]


def physical(i,A,B,D):
    n=3*i-1
    h=B+(3*i-2)*D; l=B+(3*i-3)*D; x=B+D
    w=[A+(1 if v in (0,2*i-1) else 3)*D for v in range(n)]+[h,h,l,h,h,l,x,x]
    total,upper=controls(i,A,B,D)
    assert total==sum(w) and total>0
    half=total/2
    def actual(order):
        remaining=half
        chosen=[S() for _ in w]
        for vertex in order:
            chosen[vertex]=min(w[vertex],remaining)
            remaining-=chosen[vertex]
        assert remaining==S() and sum(chosen)==half
        cost=S()
        for vert in range(n):
            for u in range(vert+i,min(n,vert+2*i)):
                cost+=chosen[vert]*chosen[u]
            cost+=chosen[vert]*(chosen[n+vert//i]+chosen[n+3+vert//i])
        for j in range(6):
            cost+=chosen[n+j]*(chosen[n+(j+1)%6]+chosen[n+6+j%2])
        return cost+chosen[n+6]*chosen[n+7]
    threshold=switch(i,A,D,ROOT5)
    if B>=threshold:
        arm=2
        order=[n+j for j in (0,2,4,7)]+list(range(2*i))
    elif (i-1)*A<=(3*i-5)*D:
        arm=0
        order=list(range(i,2*i))+[n+j for j in (0,3,2,5)]
    else:
        arm=1
        order=[n+j for j in (2,5,6,7)]+list(range(2*i))
    exact=actual(order)
    assert exact<=upper[arm] and FACTOR*upper[arm]<total*total
    if A==S() and D==as_s(1) and B==threshold:
        match=actual(list(range(i,2*i))+[n+j for j in (0,3,2,5)])
        assert match==upper[0]
        assert exact==upper[2]-as_s(F(9*(i%2),8))
    return arm


def main():
    assert hashlib.sha256(Path(__file__).with_name("verify_sharp_triangle_rule.py").read_bytes()).hexdigest()=="6f3a877f7e28471919d6d1ec3c63eaeed691870282ddf0bcde9e93a7a65869d6"
    assert COST*FACTOR==as_s(1) and RADIUS==(5*ROOT5-11)/100
    switch_poly=switch(index,a,d,Q(ROOT5))
    quadratic_rows=[(2,0,0),(1,1,0),(0,2,0),(1,0,1),(0,1,1),(0,0,2)]
    forms={};positive_determinants={}
    for name,arm,b in [("matching_zero",0,0),("interval_zero",1,0),
                       ("matching_switch",0,switch_poly),("interval_switch",1,switch_poly),
                       ("parity_switch_plus_v",2,switch_poly+v)]:
        poly=2048*margin(arm,b)
        rows=quadratic_rows if arm==2 else quadratic_rows[:3]
        assert all(e[0]<=2 and e[1:] in rows for e in poly.x.keys()|poly.y.keys())
        vals=[[poly.term((j,*exp)) for j in range(3)] for exp in rows]
        assert all(x.x.denominator==x.y.denominator==1 for row in vals for x in row)
        A,B,D=vals[:3]
        for j in range(3):
            assert A[j]>=0 and D[j]>=0
            if j==0:assert A[j]>0 and D[j]>0
            if B[j]<0:
                det=4*A[j]*D[j]-B[j]*B[j]
                assert A[j]>0 and det>=0 and (j>0 or det>0)
                positive_determinants[name+":"+str(j)]=det.pair()
        if arm==2:
            assert all(x>=0 for row in vals[3:] for x in row) and vals[5][0]>0
        forms[name]=[[x.pair() for x in row] for row in vals]
    curv={}
    for arm,name in enumerate(("matching","interval")):
        original=margin(arm,v)
        q=-original.term((0,0,0,2));assert q>0
        assert switch_poly*original==((switch_poly-v)*margin(arm,0)+v*margin(arm,switch_poly)
                                     +Q(q)*switch_poly*v*(switch_poly-v))
        curv[name]=q.pair()
    # The limiting test point has zero uniform-core mass and unit regular mass.
    b=switch(k,Q(0),Q(1),Q(ROOT5));mass,upper=controls(k,Q(0),b,Q(1))
    leading=(mass*mass).term((2,0,0,0))
    assert leading>0
    assert upper[0].term((2,0,0,0))/leading==upper[2].term((2,0,0,0))/leading==COST
    # Interval policy requires r=(9i-7)/2 from the second block, whose mass is 3i-2.
    assert (9*k-7)/2-(3*k-2)==3*(k-1)/2
    counts=[0,0,0]
    for i0 in (3,4,5,7,12,19):
        for A0,D0 in ((0,0),(0,1),(1,0),(1,1),(5,2),(3*i0-5,i0-1)):
            A0,D0=as_s(A0),as_s(D0)
            bs=switch(i0,A0,D0,ROOT5)
            for B0 in {S(),as_s(1),bs/2,bs,2*bs}:
                if A0+B0+D0>S(): counts[physical(i0,A0,B0,D0)]+=1
    out=dict(surd_format="[u,v] denotes u+v*sqrt(5)",sharp_cost=COST.pair(),
             normalization_factor=FACTOR.pair(),total_variation_radius=RADIUS.pair(),
             threshold="(9*i-5)*a/16+(sqrt(5)-2)*(3*i-2)*d/4",coefficient_scale=2048,
             coefficient_order=["a^2","a*d","d^2","a*v","d*v","v^2"],
             coefficients=forms,positive_determinants=positive_determinants,concavity_corrections=curv,
             limiting_mass_squared=leading.pair(),limiting_matching_cost=upper[0].term((2,0,0,0)).pair(),
             limiting_parity_cost=upper[2].term((2,0,0,0)).pair(),
             exact_graph_checks=dict(zip(("matching","interval","parity"),counts)))
    print(json.dumps(out,indent=2,sort_keys=True))


if __name__=="__main__":
    main()
