"""Independent equal-pair count, direct hex selections and reordered pair profiles."""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import comb
from pathlib import Path
import json
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'theory'))
import two_eisenstein_blocks as pair4
import nine_rigid_pairs as pair3

def pinned(targets, bins):
    states={0:0}
    for _ in range(bins):
        states={k:min(states[m]+comb(k-m,2) for m in states if m<=k) for k in range(targets+1)}
    return states[targets]

def partitions():
    results=[]
    for parts in combinations_with_replacement(range(10),3):
        if sum(parts)!=10:continue
        for e in range(1,6):
            largest=max(parts)
            if largest>=7 and e<5 or largest>=5 and e<3 or largest>=4 and e<2:continue
            o=6-e
            W=sum(a*(pinned(a-1,e)+pinned(10-a,o)) for a in parts if a)
            if W<=36:results.append([list(parts),e,o,W])
    assert sorted(t[-1] for t in results)==[30,30,30,32,36]
    return results

def sub(a,b):return (a[0]-b[0],a[1]-b[1])
def sq(a,b):
    x,y=sub(a,b)
    return x*x+3*y*y
def general(sites):
    if len(set(sites))!=len(sites):return False
    return all((b[0]-a[0])*(c[1]-a[1])!=(b[1]-a[1])*(c[0]-a[0]) for a,b,c in combinations(sites,3))
def hexes():
    rot=lambda p: ((p[0]-3*p[1])/2,(p[0]+p[1])/2)
    A=[(Fraction(2),Fraction(0))]
    for _ in range(5):A.append(rot(A[-1]))
    mid=[(A[j][0]+A[j-1][0],A[j][1]+A[j-1][1]) for j in range(6)]
    scales=[Fraction(1,3), Fraction(1,2),Fraction(2,3),Fraction(1)]
    out=[]
    for a,b,c in [(5,4,1),(5,5,0),(6,4,0)]:
        count=feasible=0
        for scale in scales:
            U=[(scale*x,scale*y) for x,y in mid]
            for B in combinations(U,b):
                for C in combinations([p for p in U if p not in B],c):
                    count+=1
                    if not general(A[:a]+list(B)+list(C)):continue
                    if all(sq(u,v) in {4,12,16} for Z in [B,C] for u,v in combinations(Z,2)):feasible+=1
        assert feasible==0
        out.append({"sizes":[a,b,c],"labelled_partitions":count,"valid_within_colors_and_no3":feasible})
    return out

def pairs():
    A=list(reversed(pair4.TR))
    # Deliberately change the symbolic collision pivot order, so the exceptional slopes need not coincide.
    T=pair4.TR[2:]+pair4.TR[:2]
    centers=pair4.run('triangle_center','triangle_center',A,T)
    assert not any(centers[k] for k in ('valid_distinct_placements','open_generic_rank_one','open_generic_rank_two','open_exceptions'))
    result={"center_center_orientations":centers['finite_rational_orientations'],"reordered_obtuse":[]}
    B=[(-1,1),(2,0),(0,0)]
    for typ,block in [('rhombus',pair4.RH),('center',pair4.TR)]:
        out=pair3.sweep(typ,list(reversed(block)),'obtuse',B)
        assert not any(out[k] for k in ('generic_open','special_open','pairs'))
        result['reordered_obtuse'].append([typ,out['orientations']])
    return result

if __name__=='__main__':print(json.dumps({"low_partitions":partitions(),"reoriented_hexagons":hexes(),"alternative_profiles":pairs()},indent=2,sort_keys=True))
