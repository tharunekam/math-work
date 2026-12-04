"""Entire real-plane extensions of five regular hexagon sites at four distances."""
from itertools import combinations,permutations
from fractions import Fraction as F
import json

HEX=[(2,0),(1,1),(-1,1),(-2,0),(-1,-1),(1,-1)]
H=HEX[:-1]
DIR=[(1,0),(3,1),(1,1),(0,1),(-1,1),(-3,1)]
def diff(a,b):return a[0]-b[0],a[1]-b[1]
def norm(a):return a[0]**2+3*a[1]**2
def distance(a,b):return norm(diff(a,b))
def valid(sites):
    if len(set(sites))!=len(sites):return False
    for a,b,c in combinations(sites,3):
        x,y=diff(a,c);v,w=diff(b,c)
        if x*w==y*v:return False
    return True
def palette(vs):return {distance(a,b) for a,b in combinations(vs,2)}
def main():
    old=palette(H);assert old=={4,12,16};eps=[];tried=0
    for d in DIR:
        U={2*(d[0]*s[0]+3*d[1]*s[1]) for s in H}
        radii={F(a-b,v-u) for a,b in permutations(old,2) for u,v in combinations(sorted(U),2)}
        # Handle the origin separately: it is collinear with opposite seed sites.
        assert not valid(H+[(0,0)])
        tried+=len(radii)
        for r in sorted(radii):
            p=(r*d[0],r*d[1])
            if not valid(H+[p]):continue
            ds=palette(H+[p])
            if len(ds)<=4:eps.append(p)
    assert len(set(eps))==len(eps)
    pairs=[(a,b) for a,b in combinations(eps,2) if valid(H+[a,b]) and len(palette(H+[a,b]))<=4]
    print(json.dumps({'seed':H,'axes':DIR,'distinct_radius_axis_candidates':tried,'eligible_single_sites':[[str(a),str(b)] for a,b in eps], 'eligible_pairs':[[[str(a),str(b)] for a,b in ab] for ab in pairs]},sort_keys=True))
if __name__=='__main__':main()
