"""Exact arithmetic for the cube difference 15³−2³=16³−9³=34³−33³."""
from fractions import Fraction as F
from pathlib import Path
import math

from column_verify import add, mul, root


def six_root_data():
    low = [F(9),F(2),F(33)]
    high = [F(16),F(15),F(34)]
    assert {y**3-x**3 for x,y in zip(low,high)} == {3367}
    v = (low[2]**3-low[0]**3)/(low[2]**3-low[1]**3)
    D = v*(1-v)
    d = 4222483867
    c = root(D/d)
    assert c == F(6,35929)
    def point(r,s):
        b = v*r**3
        assert 1-b == (1-v)*s**3
        return -4*D*r*s,4*D*(2*b-1)
    P = point(F(1),F(1))
    Q1 = point(low[1]/low[0],low[2]/low[0])
    Q2 = point(high[1]/high[0],high[2]/high[0])
    # The sum-of-cubes point on the dual twist produces a new rational direction.
    l,u = F(3645),F(3748)
    assert u**3-l**3==d
    X,Y = 12*d/(u-l),36*d*(u+l)/(u-l)
    B=-432*d*d
    assert Y**2 == X**3+B
    G = c**2*(X+4*B/X**2)/9, c**3*Y*(1-8*B/X**3)/27
    for S in (P,Q1,Q2,G):
        assert S[1]**2==S[0]**3+16*D**2
    return v,D,d,c,P,Q1,Q2,G


def minimal(S,c):
    x,y = S
    return x/(4*c*c),(y/(8*c**3)-F(1,2))


def projective(S):
    x,y = S
    den=math.lcm(x.denominator, y.denominator)
    return [int(x*den),int(y*den),den]


def main():
    where=Path(__file__).resolve().parent
    v,D,d,c,P,Q1,Q2,G=six_root_data()
    pts = [P,Q1,Q2,G]
    a6=(d*d-1)//4
    mins = [minimal(S,c) for S in pts]
    assert all(y*y+y==x*x*x+a6 for x,y in mins)
    gps = ','.join('['+str(x)+','+str(y)+']' for x,y in mins)
    gp = ('default(parisizemax,384000000);\nE=ellinit([0,0,1,0,'+str(a6)+']);\n'
          'P=['+gps+'];\nprint("model ",ellminimalmodel(E)[1..5]);\n'
          'print("rank ",ellrank(E,3,P));\nprint("torsion ",elltors(E));\nquit;\n')
    (where/'seed_3367.gp').write_text(gp)
    sat = ['core3367',0,0,1,0,a6,len(pts)]
    for S in mins:
        sat.extend(projective(S))
    (where/'seed_3367_sat.in').write_text(' '.join(map(str,sat))+'\n')
    print("weighted curve",v,D,"cubic normalization",c,"points",pts,"minimal",a6)


if __name__=='__main__':
    main()
