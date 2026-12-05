"""Independently replay exact-width perturbations using integer triple-sum masks."""
from itertools import combinations, combinations_with_replacement
import sys,time,json,hashlib
from pathlib import Path

REFERENCE=(0,3,18,26,43,107,160,263,386,602,874,1185,1495,1854,2292,2714)
CAPS=[(395*i**3-1)//576 for i in range(1,17)]
REF_MASK=sum(1<<x for x in REFERENCE)


def mask_for(points):
    sums=[sum(t) for t in combinations_with_replacement(points,3)]
    assert len(set(sums))==len(sums)
    return sum(1<<s for s in sums)


def solve(width):
    nodes=[0]*(width+1)
    solutions=[]
    def visit(points,bits,remaining,lower):
        nodes[width-remaining]+=1
        if not remaining:
            assert len(points)==16
            row=tuple(sorted(points))
            if all(a<=cap for a,cap in zip(row,CAPS)):
                solutions.append(row)
            return
        limits=[]
        for rank,cap in enumerate(CAPS,1):
            below=sum(a<=cap for a in points)
            needed=rank-below
            if needed>remaining:
                return
            if needed>0:
                limits.append(cap+1-needed)
        upper=min(limits,default=CAPS[-1])
        if upper<lower:
            return
        pairs=[a+b for a,b in combinations_with_replacement(points,2)]
        blocked=REF_MASK
        for ab in pairs:
            blocked|=bits>>ab
        candidates=((1<<(upper+1))-(1<<lower))&~blocked
        while candidates:
            atom=candidates&-candidates
            candidates-=atom
            x=atom.bit_length()-1
            if (bits>>(3*x))&1 or any((bits>>(2*x+a))&1 for a in points):
                continue
            more=(1<<(3*x))|sum(1<<(x+ab) for ab in pairs)|sum(1<<(2*x+a) for a in points)
            visit((*points,x),bits|more,remaining-1,x+1)
    for rest in combinations(REFERENCE[1:],15-width):
        core=(0,*rest)
        visit(core,mask_for(core),width,1)
    return nodes,solutions


if __name__=='__main__':
    for w in map(int,sys.argv[1:]):
        t=time.monotonic()
        visits,rows=solve(w)
        record=dict(width=w,nodes_by_depth=visits,solutions=rows,seconds=round(time.monotonic()-t,3),
                    command=['python','verify_rank16_mutations.py',str(w)],
                    source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
        Path(f'rank16-cells-replay-{w}.json').write_text(json.dumps(record,indent=2)+'\n')
        print(w,visits,len(rows),record['seconds'],flush=True)
