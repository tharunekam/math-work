"""Replay numerical margins and the diameter-free full-column identities."""
from fractions import Fraction as F
from itertools import permutations, product
from random import Random
import json

def main():
    gamma, cap = F(1,10**18), F(1,10**42)
    tau, theta = cap/gamma, 2*gamma
    assert gamma+5*tau+cap<theta
    assert F(1,3)-cap-2*gamma-10*tau>F(3,10)
    th2=theta+2*tau
    assert F(399,20000)+10*tau<F(1,50)-theta
    assert 8*th2<F(1,70000)
    assert (F(7,30)+7*th2)/12<F(1,50)-th2
    assert F(7,12)**2/24<F(1,50)-th2
    def pos(x):
        return max(x,F(0))
    def I(u):
        return ((F(2,5)-u/15)**2+pos((16*u-1)/15)**2/3)/8
    r=F(49,200)
    assert I(F(0))==F(1,50) and I(r)<=F(1,50)-r/12000
    umax=12000*(8*theta+3*tau)
    assert umax<F(1,10**11)
    assert F(4)*F(3,10)>r+F(1,3)+2*tau
    d=F(39,100)
    assert (d*d+pos(umax-d+F(1,3)+2*tau)**2/3)/8<F(1,50)-theta
    assert d>umax+F(1,3)+2*tau
    assert (F(2,5)-20*theta)**2<=F(4,25)-8*theta
    assert 27/(F(1,15)-tau)<410
    omega=cap+gamma+(410*theta)**2
    assert omega<F(11,10)*gamma and 307*omega<F(4,10**16)<F(1,25489800000)
    assert F(3,10)+155*F(4,10**16)<F(31,100)
    assert F(23,6*10**137)<F(1,10**135)
    assert F(7,2*10**137)+F(1,10**44)+6*F(1,10**45)<cap/3
    assert F(1,3*10**137)+2*cap/3<cap
    checks=0
    for a,b,c in product(range(-4,5),repeat=3):
        d0,d1,d2=b-c,a+c,b-a
        assert (2*a,2*b,2*c)==(d0+d1-d2,d0+d1+d2,-d0+d1+d2)
        assert 2*max(abs(a),abs(b),abs(c))<=3*max(abs(d0),abs(d1),abs(d2))
        checks+=1
    rng=Random(20261207)
    shells=0
    for _ in range(500):
        w=[rng.randrange(1,100) for _ in range(6)]
        w += [rng.randrange(1,100) for _ in range(3)]
        w=[F(v,sum(w)) for v in w]
        s=w[:6]; o=w[6:]
        deg=lambda s: [s[(j-1)%6]+s[(j+1)%6]+o[j%3] for j in range(6)]
        old=deg(s)
        assert sum(old)==2
        opp=[s[i]-s[i+3] for i in range(3)]
        a,b,c=opp
        assert [old[i]-old[i+3] for i in range(3)]==[b-c,a+c,b-a]
        v=[(s[i%3]+s[i%3+3])/2 for i in range(6)]
        new=deg(v); y=[2*v[i] for i in range(3)]
        assert [new[i] for i in range(3)]==[(old[i]+old[i+3])/2 for i in range(3)]
        nominal=[F(1,3)-(sum(y)-y[i])/2 for i in range(3)]
        assert sum(nominal)==sum(o)
        assert [o[i]-nominal[i] for i in range(3)]==[new[i]-F(1,3) for i in range(3)]
        shells+=1
    return {"status":"verified","bounded_opposite_difference_vectors":checks,"exact_random_shells":shells,
            "mean_deficit_limit":str(cap),"initial_edit_limit":str(cap),"upper_c5_edit":str(307*omega),
            "rounded_min_order_ratio":"1e137","vanishing_core_cutoff":"1e-44"}

if __name__=="__main__":
    print(json.dumps(main(),indent=2))
