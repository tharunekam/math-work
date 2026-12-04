"""All Eisenstein five-distance extensions containing a five-of-six hexagon seed."""
from itertools import combinations,product
from fractions import Fraction as F
from math import isqrt
import json
from hexagon_five_extensions import H,DIR,valid,palette,norm,diff

def roots(a):
    if a<0:return []
    x,y=isqrt(a.numerator),isqrt(a.denominator)
    if x*x!=a.numerator or y*y!=a.denominator:return []
    return set((F(x,y),-F(x,y)))
def candidates():
    old=palette(H)
    points=set()
    for v,w in combinations(H,2):
        x,y=diff(w,v);q=norm((x,y))
        for a,b in product(old,repeat=2):
            alpha=F(q+a-b,2*q)
            for beta in roots((F(a,q)-alpha**2)/3):
                points.add((v[0]+alpha*x-3*beta*y,v[1]+alpha*y+beta*x))
    for x,y in DIR:
        q=norm((x,y))
        for a,v in product(old,H):
            U=2*(x*v[0]+3*y*v[1])
            for disc in roots(F(U*U-4*q*(4-a))):
                r=(U+disc)/(2*q)
                points.add((x*r,y*r))
    return sorted(p for p in points if valid(H+[p]) and len(palette(H+[p]))<=5)
def encode(sites):return [[str(x),str(y)] for x,y in sites]
def main():
    cand=candidates();results={}
    for k in range(1,6):
        obs=[]
        for ss in combinations(cand,k):
            sites=H+list(ss)
            if valid(sites) and len(palette(sites))<=5:
                obs.append(encode(ss))
        results[5+k]=obs
        if not obs:break
    print(json.dumps({'seed':H,'eligible_individual_points':len(cand),'results':results},sort_keys=True))
if __name__=='__main__':main()
