"""Replay the independent six-path pin elimination on the J=K=(0,3) hull."""
from pathlib import Path
import sys
from thirteen_multi_algebra import rows,graph
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'global_forcing'))
from verify_six_seven_unary import P, pin_branches, factors, rank
from itertools import product,combinations
def run():
    J=K=(0,3)
    b=tuple(map(int,'1101101101110'))
    records=[r for j,k,w,r,sz in rows('thirteen_six_seven_ranks.txt') if (j,k,w,sz)==(J,K,b,(6,7))]
    assert len(records)==1
    r=records[0]
    ranks=''.join(str(s) for i in range(13) for j in range(1,7) for s in r[i,j])
    A=(6,0,7,1,8,2)
    B=(9,3,10,4,11,5,12)
    neighbors=graph(J,K)[1]
    for path in [A,B]:
        assert all(v in neighbors[u] for u,v in zip(path,path[1:]))
        assert all(len(neighbors[v])==2 for v in path[1:-1])
        assert len({(v-u)%13<(w-u)%13 for u,v,w in zip(path,path[1:],path[2:])})==1
    intervals=[]
    for k in range(1,7):
        rp=[rank(ranks,path[i],path[i+k]) for path in (A,B) for i in range(len(path)-k)]
        intervals.append(range(max(lo for lo,hi in rp),1+min(hi for lo,hi in rp)))
    forbidden=set().union(*(factors(p-q) for p,q in combinations(P,2)))
    for assignment in product(*intervals):
        if len(set(assignment))<6:continue # The separate order-eleven proof covers collisions.
        known=dict(zip(assignment,P))
        branches={}
        possible=None
        for pin in (6,2,0,7,1,8):
            branches[pin]=pin_branches(ranks,B,pin,known)
            if not any(fs is None for fs,c in branches[pin]):
                fs=set().union(*(fs for fs,c in branches[pin]))-forbidden
                possible=fs if possible is None else possible & fs
            if possible==set():break
        assert possible is not None,(assignment,'positive-dimensional')
        for f in possible:
            forced=[pin for pin,ss in branches.items() if all(c.rem(f)==0 for fs,c in ss if fs is None or f in fs)]
            assert len(forced)>=3,(assignment,f.as_expr(),forced)
        print('distinct ranks',assignment,'retained factors',len(possible),flush=True)

if __name__=='__main__':run()
