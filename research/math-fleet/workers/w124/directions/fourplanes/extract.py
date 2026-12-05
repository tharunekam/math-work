"""Find an exact maximum compatible subfamily of a nearly disjoint row table."""
from itertools import combinations
from pathlib import Path
from collections import Counter
import sys
from build import read_blocks, write_rows
from neighborhood import residual


def solve(rows, protected=52):
    edge_owners={}
    edges=set()
    for i,row in enumerate(rows):
        for e in combinations(sorted(row),2):
            for j in edge_owners.setdefault(e,[]): edges.add((j,i))
            edge_owners[e].append(i)
    assert not any(i<protected and j<protected for i,j in edges)
    def rec(edges):
        if not edges:return frozenset()
        degree=Counter(i for e in edges for i in e)
        a,b=max(edges,key=lambda e:degree[e[0]]+degree[e[1]])
        return min(({i}|rec(tuple(e for e in edges if i not in e)) for i in (a,b) if i>=protected),key=len)
    drop=rec(tuple(edges))
    return [r for i,r in enumerate(rows) if i not in drop],drop,len(edges)


if __name__=='__main__':
    rows=read_blocks(Path(sys.argv[1]))
    chosen,drop,conf=solve(rows)
    opt=sorted(set(residual(chosen)))
    fixed=len(chosen)
    tail,d,_=solve(opt,0)
    allrows=chosen+tail
    print('source',len(rows),'conflicts',conf,'drop',sorted(drop),'retained',fixed,'additional',len(tail),'final',len(allrows),flush=True)
    write_rows(Path(sys.argv[2]),allrows)
