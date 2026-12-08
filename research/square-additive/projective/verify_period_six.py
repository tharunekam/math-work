"""Independently verify the six-element obstruction orbit on the elliptic curve modulo 53."""
from itertools import permutations
from fractions import Fraction
import json
from pathlib import Path
from padic_pencil import STRONG_SEXTUPLE
from elliptic_sextuples import one_prime

def main():
    p=53
    curve=[(x,y) for x in range(p) for y in range(p) if (y*y-(x+42)*(x+41)*(x+5))%p==0]
    def add(X,Y):
        # Intersect the secant/tangent with the cubic and reflect the third point.
        if X is None:return Y
        if Y is None:return X
        x,y=X;z,v=Y
        if x==z and (y+v)%p==0:return None
        if x==z:numerator=(x+42)*(x+41)+(x+42)*(x+5)+(x+41)*(x+5);denominator=2*y
        else:numerator=v-y;denominator=z-x
        slopes=[d for d in range(p) if (d*denominator-numerator)%p==0]
        assert len(slopes)==1
        h=slopes[0];w=(h*h-42-41-5-x-z)%p
        result=(w,(h*(x-w)-y)%p);assert result in curve
        return result
    P,S=(0,36),(1,17)
    assert add(S,add(S,S)) is None
    step=add(P,P);Q=P;orbit=[]
    while not orbit or Q!=P:
        assert len(orbit)<7
        U=add(Q,S);V=add(Q,(1,36))
        # Here the ordinate of -S is -17 = 36.
        marks=[X[0]*pow(36,-1,p)%p for X in (Q,U,V)]
        assert sorted(marks)==[0,37,52]
        orbit.append(dict(Q=Q,plus=U,minus=V,marks=marks));Q=add(Q,step)
    assert len(orbit)==6
    assert one_prime(STRONG_SEXTUPLE[:3],p)['masks']==[0]*6
    data=dict(prime=p,curve_shifts=[42,41,5],curve_points=len(curve)+1,P=P,S=S,step=step,orbit=orbit)
    Path(__file__).with_name('period-six.json').write_text(json.dumps(data,indent=1)+'\n')
    print('Complete odd-multiple orbit:',len(orbit),'points; six exclusion masks are empty.')

if __name__=='__main__':main()
