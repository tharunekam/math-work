"""Exhaust every zero-phase placement of two copies of each 8-point pool."""
from collections import Counter
from itertools import combinations
import json

P=63
def field():
    values=[]
    x=1
    for i in range(P):
        values.append(x)
        x <<= 1
        if x & 64:
            x ^= 0x43  # X^6+X+1
    assert x==1 and len(set(values))==63
    # Trace from F_64 to F_8 at alpha^i is alpha^i + alpha^(8i).
    D=[i for i,x in enumerate(values) if x^values[(8*i)%P]==1]
    E=sorted(5*d%P for d in D)
    assert len(D)==len(E)==8
    return D,E


def enumerate_order(D,E,order):
    windows={pool:[i for i,ch in enumerate(order) if ch==pool] for pool in ('D','E')}
    # Each (pool,residue) has its own variable, including common residues.
    variables=[(pool,r) for pair in zip(D,E) for pool,r in zip(('D','E'),pair)]
    placements=[[r+P*w for w in windows[pool]] for pool,r in variables]
    counts=[0]*17
    witness=[]
    best=-1
    nodes=0
    chosen=[]
    def rec(i,occupied):
        nonlocal best,nodes,witness
        nodes+=1
        if i==len(variables):
            n=len(chosen)
            counts[n]+=1
            if n>best:
                best=n;witness=sorted(chosen)
            return
        for x in placements[i]:
            extra=0
            for y in chosen:
                bit=1<<abs(x-y)
                if bit & (extra|occupied):break
                extra |= bit
            else:
                chosen.append(x);rec(i+1,occupied|extra);chosen.pop()
        rec(i+1,occupied)
    rec(0,0)
    diffs=sorted(y-x for x,y in combinations(witness,2))
    assert len(diffs)==len(set(diffs))==best*(best-1)//2
    for pool,S in [('D',D),('E',E)]:
        rs=[x%P for x in witness if order[x//P]==pool]
        assert len(set(rs))==len(rs) and set(rs)<=set(S)
    return dict(order=order,maximum=best,optimal_assignments=counts[best],witness=witness,
                valid_by_cardinality=counts,recursive_nodes=nodes)


def main():
    D,E=field()
    corr=Counter((d-e)%P for d in D for e in E)
    hist=Counter(corr.get(t,0) for t in range(P))
    assert max(hist)==3
    orders=[''.join('D' if j in ds else 'E' for j in range(4))
            for ds in combinations(range(4),2)]
    return dict(field='F2[X]/(X^6+X+1)',generator='X',period=P,D=D,E=E,
                common_residues=sorted(set(D)&set(E)),phase=0,
                translate_intersection_histogram=dict(sorted(hist.items())),
                total_assignments_per_order=3**16,
                orders=[enumerate_order(D,E,order) for order in orders])

if __name__=='__main__':print(json.dumps(main(),indent=2))
