"""Fully rational replay of a point missed by the independent-wing tangent grid."""
from fractions import Fraction as F
from math import lcm
from pathlib import Path
import json
from model import ALL,NEIGHBORS,EDGES,vertices,exact_half
from independent_pairs import pair_half,maximal_sets
def best_threshold(w, grid=None):
    def mass(mask):
        return sum(w[j] for j in vertices(mask))
    half=sum(w)//2
    total=sum(w)
    best=None
    masks=maximal_sets()
    for a in masks:
        r=half-mass(a)
        if r<=0:return 0
        cutoffs=[] if grid is None else [b*total for b in grid if 50*r*b<=total]
        if grid is not None and not cutoffs:continue
        left=sorted((mass(NEIGHBORS[j]&a),j) for j in vertices(ALL^a))
        for b in masks:
            avail=0
            for c,j in left:
                if b>>j&1:
                    avail+=w[j]
                    if avail>=r:
                        if grid is not None and c>max(cutoffs):break
                        cost=2*r*c
                        best=cost if best is None else min(best,cost)
                        break
    return best



def minimum_pair(w):
    half=sum(w)//2
    m=[0]*(ALL+1);e=[0]*(ALL+1)
    for b in range(1,ALL+1):
        bit=b&-b;i=bit.bit_length()-1;prev=b^bit
        m[b]=m[prev]+w[i];e[b]=e[prev]+2*w[i]*m[prev&NEIGHBORS[i]]
    best=None
    for b in range(ALL+1):
        r=half-m[b]
        if r<0:continue
        for j in vertices(ALL^b):
            if w[j]<r:continue
            d=ALL^b^(1<<j)
            q=e[b]+e[d]+2*(r*m[b&NEIGHBORS[j]]+(w[j]-r)*m[d&NEIGHBORS[j]])
            if best is None or q<best[0]:best=q,b,j,r
    return best


def replay(w):
    S=lcm(2,*(x.denominator for x in w));iw=[int(x*S) for x in w]
    assert sum(iw)==S and all(v>=0 for v in iw)
    assert all(5*sum(iw[j] for j in vertices(I))<2*S for I in maximal_sets())
    for a,b in ((8,9),(11,12),(9,14),(12,15)):
        assert iw[a]+iw[b]>0
    assert iw[8]+iw[10]+iw[12]+iw[15]<=iw[9]+iw[11]+iw[13]+iw[14]
    assert sum(iw[:8])*2>S
    energy=2*sum(w[a]*w[b] for a,b in EDGES)
    assert 25*energy>4
    def describe(ans):
        q,b,j,r=ans
        return {'energy':str(F(q,S*S)),'mask':b,'pivot':j,'residual':str(F(r,S))}
    p=pair_half(iw)
    return {'weights':list(map(str,w)),'scale':S,'core_mass':str(sum(w[:8])),
      'full_energy':str(energy),
      'minimum_threshold_upper_bound':str(F(best_threshold(iw),S*S)),
      'best_sorted_independent_pair':describe(p),'best_half':describe(exact_half(iw)),
      'best_complementary_pair':describe(minimum_pair(iw))}


if __name__=='__main__':
    denominator = 1343100
    numerator = [8135, 118335, 118335, 114046, 114884, 122820, 122772, 113898, 7101, 127209, 118335, 118335, 114046, 15975, 0, 8874]
    result = replay(tuple(F(n,denominator) for n in numerator))
    assert F(result['minimum_threshold_upper_bound']) > F(1,25)
    assert F(result['best_sorted_independent_pair']['energy']) < F(1,25)
    assert F(result['best_complementary_pair']['energy']) < F(2,25)
    print(json.dumps(result,indent=2))
