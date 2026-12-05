"""Replay the supplied branching tree by independently completing each indicated pair."""
from itertools import combinations
from pathlib import Path
import json,sys
from collections import Counter

def kind(row):
    return (sum(p in range(1,14) for p in row),sum(p in range(14,27) for p in row))

def verify(rows,tree):
    points=set(range(1,67));nodes=0;leaves=0;largest=0
    profiles=Counter(map(kind,rows));assert profiles[3,1]+profiles[1,3]==39
    assert sum(profiles[3,v] for v in (0,1))==26 and sum(profiles[v,3] for v in (0,1))==26
    assert all(len(r)==6 and len(set(r))==6 and set(r)<=points for r in rows)
    def walk(core,node):
        nonlocal nodes,leaves,largest
        nodes+=1
        seen={b for r in core for b in combinations(sorted(r),2)};assert len(seen)==15*len(core)
        e=tuple(sorted(node['uncovered_pair']));assert e not in seen and len(e)==2
        allowed={}
        for p in points:
            covered={a if a!=p else b for a,b in seen if p==a or p==b}
            deficit=13-len(covered)//5
            assert len(covered)%5==0
            x=deficit if p<=13 else 13-len(covered&set(range(1,14)))
            y=deficit if 14<=p<=26 else 13-len(covered&set(range(14,27)))
            allowed[p]={k for k,v in {(1,0):deficit-y,(0,1):deficit-x,(1,1):x+y-deficit}.items() if v>0}
        def open_pair(a,b):return (min(a,b),max(a,b)) not in seen
        available=[p for p in sorted(points-set(e)) if all(open_pair(p,q) for q in e)]
        candidates=[]
        for c in combinations(available,4):
            b=tuple(sorted(e+c))
            if all(kind(b) in allowed[p] for p in b) and all(open_pair(p,q) for p,q in combinations(c,2)):
                candidates.append(b)
        supplied=[tuple(t['required_block']) for t in node['cases']]
        assert sorted(supplied)==sorted(candidates)
        largest=max(largest,len(candidates))
        if not candidates:leaves+=1
        for b,child in zip(supplied,node['cases']):walk(core+[b],child['refutation'])
    walk(rows,tree)
    return {'input_blocks':len(rows),'result':'no full completion preserving the two projections','verified_nodes':nodes,'empty_candidate_leaves':leaves,'largest_branch':largest}
if __name__=='__main__':
    rows=[tuple(map(int,line.split())) for line in Path(sys.argv[1]).read_text().splitlines()]
    print(json.dumps(verify(rows,json.loads(Path(sys.argv[2]).read_text())),indent=2))
