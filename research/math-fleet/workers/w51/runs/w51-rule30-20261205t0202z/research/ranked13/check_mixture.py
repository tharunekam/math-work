"""Check common-input equal-return observability for all gaps >=7 after 101011."""

from collections import deque
from hashlib import sha256
from pathlib import Path
import json

# Packed bit j is the physical cell at j+1.
D = 8
SIZE = 1<<D
FULL = (1<<SIZE)-1
ODD = sum(1<<i for i in range(1,SIZE,2))
CORE = "101011"
STEPS = {}
for c in (0,1):
    for x in range(SIZE):
        ys=set()
        for z in (0,1):
            v=[c,*((x>>i)&1 for i in range(D)),z]
            ys.add(sum((v[i]^(v[i+1]|v[i+2]))<<i for i in range(D)))
        STEPS[c,x] = sum(1<<y for y in ys)


def bits(z):
    while z:
        low=z&-z
        yield low.bit_length()-1
        z-=low


def image(s,c):
    out=0
    for x in bits(s):out|=STEPS[c,x]
    return out


def first_ten(x):
    states={0:1<<x}
    for tick,c in enumerate(map(int,CORE+"0000")):
        nxt={}
        for word,s in states.items():
            for val,eligible in ((0,FULL^ODD),(1,ODD)):
                z=s&eligible
                if z:
                    w=word|((c|val)<<tick)
                    nxt[w]=nxt.get(w,0)|image(z,c)
        states=nxt
    return tuple(sorted(states.items()))


def scc(edges):
    rev={x:set() for x in edges}
    for x,ys in edges.items():
        for y in ys:rev[y].add(x)
    entered=set();order=[]
    for seed in edges:
        if seed in entered:continue
        entered.add(seed);stack=[(seed,iter(edges[seed]))]
        while stack:
            x,it=stack[-1];y=next(it,None)
            if y is None:order.append(x);stack.pop()
            elif y not in entered:entered.add(y);stack.append((y,iter(edges[y])))
    groups=[];done=set()
    for seed in reversed(order):
        if seed in done:continue
        done.add(seed);vs=[seed]
        for x in vs:
            for y in rev[x]:
                if y not in done:done.add(y);vs.append(y)
        if len(vs)>1 or seed in edges[seed]:groups.append(sorted(vs))
    return groups


def main():
    snap=tuple(first_ten(x) for x in range(SIZE))
    tables={}
    seen={}
    q=4
    while snap not in seen:
        # Vacuum-free after 4 whites, hence every further observation is one.
        assert all(not (s&~ODD) for v in snap for _,s in v)
        seen[snap]=q
        if q>=7:tables[q]=snap
        snap=tuple(tuple((w,image(s,0)) for w,s in row) for row in snap)
        q+=1
    assert (seen[snap],q)==(22,26)
    all_edges={x:{y for tab in tables.values() for _,s in tab[x] for y in bits(s)} for x in range(SIZE)}
    groups=scc(all_edges)
    reports=[]
    for g in groups:
        mask=sum(1<<x for x in g)
        transitions={(x,q):[(y,w) for w,s in tab[x] for y in bits(s&mask)] for q,tab in tables.items() for x in g}
        lengths=[]
        # Compare two paths that start at the same state, always choose the same
        # gap, and keep both paths in their common recurrent component.
        for base in g:
            st=(base,base,False);found={st};todo=deque([st])
            while todo:
                a,b,bad=todo.popleft()
                for gap in tables:
                    for aa,ow in transitions[a,gap]:
                        for bb,pw in transitions[b,gap]:
                            v=(aa,bb,bad or ow!=pw)
                            if v not in found:found.add(v);todo.append(v)
            assert (base,base,True) not in found
            lengths.append(len(found))
        reports.append(dict(states=g,number=len(g),min_pair_reach=min(lengths),max_pair_reach=max(lengths)))
    return dict(word=CORE,width=D,first_guaranteed_black_east_after_four_padding_ticks=True,
                first_repeated_relation=[seen[snap],q],representative_gaps=sorted(tables),components=reports,
                reachable_unequal_masked_return_for_same_gap_schedule=False)


if __name__=="__main__":
    print(json.dumps(main(),indent=2))
