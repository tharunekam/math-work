"""Exact rational elliptic-curve computations on the Sadowski five-input family."""
from fractions import Fraction as F
from math import isqrt
from itertools import combinations
from collections import defaultdict


def pell(count):
    points = []
    for u, s in ((1,1),(10,2),(34,6),(109,19)):
        for k in range(2*count+3):
            if (u-23)%33==0 and u>23:
                points.append(((u-23)//33,s))
            u,s = 23*u+132*s,4*u+23*s
    return sorted(points)[:count]


def known(t,s):
    return [0,t,(21*t+13-3*s)//2,4*t+1,(21*t+13+3*s)//2,
            (16*t*t+20*t+5)*(144*t**3+276*t*t+157*t+24)]


def point(x,a,b,c):
    sq=(a*x+1)*(b*x+1)*(c*x+1)
    y=isqrt(sq)
    assert y*y==sq
    return (F(a*b*c*x),F(a*b*c*y))


class Curve:
    def __init__(self,a,b,c):
        self.a2=a*b+a*c+b*c
        self.a4=a*b*c*(a+b+c)
        self.d=a*b*c

    def add(self,p,q):
        if p is None or q is None:return q if p is None else p
        x,y=p;z,w=q
        if x==z:
            if y+w==0:return None
            m=(3*x*x+2*self.a2*x+self.a4)/(2*y)
        else:m=(w-y)/(z-x)
        u=m*m-self.a2-x-z
        return (u,m*(x-u)-y)

    def neg(self,p):return (p[0],-p[1]) if p else None


def relations(t,s):
    a,b,c=1,12*t+7,12*t*t+19*t+8;curve=Curve(a,b,c)
    xs=known(t,s);P=[point(x,a,b,c) for x in xs]
    tors=[(F(-a*b),F(0)),(F(-a*c),F(0)),(F(-b*c),F(0))]
    out={}
    for k,p in enumerate(P):
        for j,q in enumerate(P[:k+1]):
            for sign in (1,-1):
                r=curve.add(p, q if sign==1 else curve.neg(q))
                for tr,T in enumerate([None]+tors):
                    v=curve.add(r,T)
                    if v and any(v[0]==h[0] for h in P):
                        out[(k,j,sign,tr)]=[(i,1 if v==h else -1) for i,h in enumerate(P) if h[0]==v[0]][0]
    return out


if __name__=='__main__':
    pts=pell(5)
    for t,s in pts[:2]:
        print(t,s,known(t,s));print(relations(t,s))
