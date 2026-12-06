#!/usr/bin/env python3
"""Independent finite regression: enumerate injective radius-2 hexagon maps;
check predicted group classification and actual cycles on constructive witnesses."""
from itertools import combinations
from math import gcd
import json

BALL = [(u,v) for u in range(-2,3) for v in range(-2,3)
        if max(abs(u),abs(v),abs(u+v)) <= 2]
assert len(BALL) == 19

def allowed(m,n):
    return ((m == 1 and (n == 19 or n >= 21)) or
            (m == 2 and n >= 14) or (m == 3 and n >= 9) or
            (m == 4 and n >= 12) or m >= 5)

def connected(m,n,a,b):
    x,y=a; z,w=b
    return gcd(x*w-y*z, m*y, m*w, n*x, n*z, m*n) == 1

def injective(m,n,a,b):
    return len({((u*a[0]+v*b[0])%m, (u*a[1]+v*b[1])%n)
                for u,v in BALL}) == len(BALL)

def explicit(m,n):
    k = (8 if n == 19 else 5) if m == 1 else {2:3,3:2,4:2}.get(m,0)
    return (0,1),(1%m,k)

def has_cycle(m,n,a,b,length):
    # Explicit adjacency, independent of the norm or arithmetic criterion.
    N=m*n; S=[(0,0),a,b]; adj=[[] for _ in range(2*N)]
    for x in range(m):
        for y in range(n):
            i=x*n+y
            for z,w in S:
                j=N+((x+z)%m)*n+(y+w)%n
                adj[i].append(j); adj[j].append(i)
    assert all(len(set(row)) == 3 for row in adj)
    # Translation and side-swap make the graph vertex-transitive.
    def dfs(v,seen,remaining):
        if remaining == 1: return 0 in adj[v]
        return any(dfs(w,seen|{w},remaining-1) for w in adj[v] if w not in seen)
    return dfs(0,{0},length)

rows=[]; tested=good=actual=0
for m in range(1,9):
    for n in range(max(m,3),81):
        if n%m or m*n>100: continue
        group=[(x,y) for x in range(m) for y in range(n) if (x,y)!=(0,0)]
        count=0
        for a,b in combinations(group,2):
            if not connected(m,n,a,b): continue
            tested+=1
            if injective(m,n,a,b): count+=1
        assert bool(count)==allowed(m,n),(m,n,count)
        good+=count
        if count:
            a,b=explicit(m,n)
            assert connected(m,n,a,b) and injective(m,n,a,b)
            assert not has_cycle(m,n,a,b,4)
            assert not has_cycle(m,n,a,b,8)
            actual+=1
        rows.append([m,n,count])
# For arbitrary sizes beyond exhaustive bound, test the actual construction.
large=[]
for m,n in [(1,101),(2,102),(3,102),(4,100),(5,100),(8,104),(20,100)]:
    a,b=explicit(m,n)
    assert allowed(m,n) and connected(m,n,a,b) and injective(m,n,a,b)
    assert not has_cycle(m,n,a,b,4) and not has_cycle(m,n,a,b,8)
    large.append([m,n]);actual+=1
print(json.dumps(dict(groups=len(rows),generating_pairs=tested,good_pairs=good,
                      explicit_graph_checks=actual,large=large,rows=rows),separators=(',',':')))
