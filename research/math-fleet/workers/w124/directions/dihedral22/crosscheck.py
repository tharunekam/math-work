"""Independently develop each starter and solve its pair-orbit exact cover."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json
from prepare import connection_sets,multiply

def check(conn):
    edges=sorted({tuple(sorted((u,multiply(u,x)))) for u in range(22) for x in conn})
    point={e:i for i,e in enumerate(edges)}
    action=[[point[tuple(sorted(multiply(g,v) for v in edge))] for edge in edges] for g in range(22)]
    pairs=[p for p in combinations(range(66),2) if set(edges[p[0]]).isdisjoint(edges[p[1]])]
    column={p:min(tuple(sorted((g[p[0]],g[p[1]]))) for g in action) for p in pairs}
    col_ids={q:i for i,q in enumerate(sorted(set(column.values())))}
    orbit_sizes=Counter(column.values())
    h=action[11];fixed=tuple(i for i,v in enumerate(h) if v==i)
    two=[(i,v) for i,v in enumerate(h) if i<v]
    opts=[]
    for init in ([(),fixed] if fixed else [()]):
        for s in combinations(two,(6-len(init))//2):
            row=init+tuple(v for p in s for v in p)
            if len({v for i in row for v in edges[i]})!=12: continue
            developed={tuple(sorted(g[i] for i in row)) for g in action[:11]}
            pp=[p for b in developed for p in combinations(b,2)]
            if len(set(pp))!=165:continue
            used={column[p] for p in pp}
            assert sum(orbit_sizes[k] for k in used)==165
            opts.append(sum(1<<col_ids[k] for k in used))
    by_col=[[m for m in opts if m>>i&1] for i in range(len(col_ids))]
    total=0
    def search(rem):
        nonlocal total
        if not rem:total+=1;return
        best=None
        for i,choices in enumerate(by_col):
            if not (rem>>i&1):continue
            possible=[m for m in choices if (m&rem)==m]
            if not possible:return
            if best is None or len(possible)<len(best):best=possible
        for m in best:search(rem^m)
    search((1<<len(col_ids))-1)
    return dict(connection=conn,admissible_starters=len(opts),exact_covers=total)
if __name__=='__main__':
    for i,c in enumerate(connection_sets()):
        print(json.dumps(dict(instance=f'g{i:02d}',**check(c))),flush=True)
