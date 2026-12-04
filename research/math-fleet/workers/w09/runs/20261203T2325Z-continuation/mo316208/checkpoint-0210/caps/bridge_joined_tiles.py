"""Neutral rows with two or three long bridges sharing one integer pole."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from bridge_local_cp import poles

def joined(need,K):
    ne=set(need);roof=max(u for u,k in ne)
    for z in range(roof+1):
        branches=[]
        for l in range(2,K+1,2):
            for s in (-1,1):
                u=z+s*l;c=2*u-z
                for eps in (-1,1):
                    if (u,int(eps<0))not in ne:continue
                    d=-s*l//(2*eps);a,b=c-d,c+d
                    if (a,0)not in ne or (b,1)not in ne:continue
                    bridge=(u,-l) if eps>0 else (-l,u)
                    branches.append((Fraction(2*eps*s,l),l,eps,bridge,(a,b)))
        for x,y in combinations(branches,2):
            if x[1:3]==y[1:3] or x[3][0]==y[3][0] or x[3][1]==y[3][1]:continue
            w=x[0]+y[0]
            if w and w.numerator in (-1,1):
                d=int(1/w);a,b=z-d,z+d
                if (a,0)in ne and (b,1)in ne:yield [x[3],x[4],y[3],y[4],(a,b)]
        byweight=defaultdict(list)
        for j,r in enumerate(branches):byweight[r[0]].append((j,r))
        for i,x in enumerate(branches):
            for j in range(i+1,len(branches)):
                y=branches[j]
                if x[1:3]==y[1:3]:continue
                for k,w in byweight[-x[0]-y[0]]:
                    if k<=j or w[1:3]in (x[1:3],y[1:3]):continue
                    yield [x[3],x[4],y[3],y[4],w[3],w[4]]

def check(edges):
    sums=defaultdict(Fraction)
    for e in edges:
        for z,w in poles(e):sums[z]+=w
    assert not any(sums.values())
