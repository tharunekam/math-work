"""Exhaustively find minimum binary masses invisible to three/four evaluations over F3."""
from itertools import combinations, product
import json


def trial(tangent, k):
    p=3
    if tangent:
        mats=[(a,b,c,-a%3) for a,b,c in product(range(3),repeat=3)]
    else:
        mats=[(a,b,c,d) for a,b,c,d in product(range(3),repeat=4) if (a*d-b*c)%3==1]
    dirs=[(1,0),(0,1),(1,1),(1,2)][:k]
    # Every physical evaluation cell contains exactly three matrices. Two
    # positional bits therefore encode each subset count with zero carry.
    def projection(A,v):
        a,b,c,d=A;x,y=v
        return ((a*x+b*y)%p,(c*x+d*y)%p)
    cells={(i,z):j for j,(i,z) in enumerate((i,z) for i,v in enumerate(dirs)
                           for z in sorted({projection(A,v) for A in mats}))}
    weights=[sum(1<<(2*cells[i,projection(A,v)]) for i,v in enumerate(dirs)) for A in mats]
    anchor=mats.index((0,0,0,0) if tangent else (1,0,0,1))
    other=[i for i in range(len(mats)) if i!=anchor]
    baseline=[]
    for h in range(1,10):
        seen={}
        for tail in combinations(other,h-1):
            indices=(anchor,)+tail
            seen[sum(weights[i] for i in indices)]=indices
        for alt in combinations(other,h):
            match=seen.get(sum(weights[i] for i in alt))
            if match is None:continue
            assert not (set(match)&set(alt))
            lhs=[mats[i] for i in match];rhs=[mats[i] for i in alt]
            assert all(sorted(projection(A,v) for A in lhs)==sorted(projection(A,v) for A in rhs) for v in dirs)
            return dict(model='tangent' if tangent else 'SL2',p=3,k=k,h=h,
                        rejectedSizes=baseline,left=lhs,right=rhs)
        baseline.append(h)
    raise ValueError('search limit')


if __name__=='__main__':
    print(json.dumps([trial(t,k) for t in (False,True) for k in (3,4)],separators=(',',':')))
