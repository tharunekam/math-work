#!/usr/bin/env python3
"""Check the same translation-triple construction over four explicit rings."""
from itertools import combinations
import hashlib, json

def arithmetic(kind):
    if kind == "Z/9":
        return 1, lambda x,y:(x+y)%9, lambda x,y:x*y%9
    one = 4 if kind == "F3 x F3" else 1
    def add(x,y): return (x%3+y%3)%3 + 3*((x//3+y//3)%3)
    def mul(x,y):
        a,b,c,d = x%3,x//3,y%3,y//3
        if kind == "F3 x F3": return a*c%3 + 3*(b*d%3)
        e2 = 0 if kind == "F3[e]/(e^2)" else 2
        return (a*c+e2*b*d)%3 + 3*((a*d+b*c)%3)
    return one,add,mul

def check(kind):
    one,add,mul=arithmetic(kind)
    remaining=set(range(9))
    parts=[]
    while remaining:
        start=min(remaining)
        cycle=[]
        x=start
        while x in remaining:
            remaining.remove(x)
            cycle.append(x)
            x=add(x,one)
        assert x == start and len(cycle) in [3,9]
        parts += [cycle[i:i+3] for i in range(0,len(cycle),3)]
    color={x:c for c,part in enumerate(parts) for x in part}
    assert len(color)==9 and len(parts)==3
    for part in parts:
        for x,y in combinations(part,2):
            d,= [v for v in range(9) if add(v,y)==x]
            assert any(mul(d,v)==one for v in range(9))
    adj=[set() for _ in range(81)]
    for i,x in divmods():
        for j,y in divmods():
            if color[i]!=color[j] and add(x,y)==mul(i,j):
                adj[9*i+x].add(9*j+y)
    assert all(len(n)==6 and v not in n for v,n in enumerate(adj))
    assert all(v in adj[w] for v,n in enumerate(adj) for w in n)
    counts = [len(adj[v] & adj[w]) for v,w in combinations(range(81),2)]
    assert max(counts)==1 and sum(counts)==1215
    edges=''.join(f'{i},{j}\n' for i,n in enumerate(adj) for j in sorted(n) if i<j)
    return {'ring':kind,'parts':parts,'vertices':81,'degree':6,'edges':243,
            'pairs_with_one_common_neighbor':sum(counts),'edge_sha256':hashlib.sha256(edges.encode()).hexdigest()}

def divmods(): return (divmod(v,9) for v in range(81))
if __name__=='__main__':
    print(json.dumps([check(k) for k in ['Z/9','F3 x F3','F3[e]/(e^2)','F9']],indent=2))
