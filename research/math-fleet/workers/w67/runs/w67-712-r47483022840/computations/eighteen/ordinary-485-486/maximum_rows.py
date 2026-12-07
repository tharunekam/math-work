"""Enumerate sharp directed orientations on the sixteen ordinary extremizers."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import gzip
import json
import sys

def bits(m):
    while m:
        a=m&-m
        yield a.bit_length()-1
        m^=a

def maximal(P,X,used,G):
    if not P:
        if not X:yield used
        return
    pivot=next(bits(P|X))
    take=P&~G[pivot]
    for v in bits(take):
        b=1<<v
        yield from maximal(P&G[v],X&G[v],used|b,G)
        P^=b;X|=b

def largest_rows(word,n):
    triples=[t for t,b in zip(combinations(range(n),3),word) if b=='1']
    full=(1<<n)-1
    sets=[]
    for v in range(n):
        G=[full&~(1<<v|1<<j) for j in range(n)]
        for tri in triples:
            if v not in tri:continue
            a,b=[x for x in tri if x!=v]
            G[a]&=~(1<<b);G[b]&=~(1<<a)
        rows=list(maximal(full^(1<<v),0,0,G))
        k=max(m.bit_count() for m in rows)
        sets.append([m for m in rows if m.bit_count()==k])
    return sets

def assignments(options,remaining,placed):
    if not remaining:
        yield tuple(placed)
        return
    v=min(bits(remaining),key=lambda i:len(options[i]))
    nextmask=remaining^(1<<v)
    for m in options[v]:
        new=options.copy()
        for j in bits(m&nextmask):
            new[j]=[r for r in new[j] if not r>>v&1]
            if not new[j]:break
        else:
            placed[v]=m
            yield from assignments(new,nextmask,placed)

def components(masks,n):
    seen=0;out=[]
    for i in range(n):
        if seen>>i&1:continue
        comp=1<<i;front=comp
        while front:
            nxt=0
            for v in bits(front):nxt|=masks[v]
            front=nxt&~comp;comp|=front
        seen|=comp;out.append(comp.bit_count())
    return tuple(sorted(out))

def audit(src,dst):
    counts=Counter();classes=[];n=18
    with gzip.open(dst,'wt') as out:
        for i,w in enumerate(Path(src).read_text().splitlines()):
            sets=largest_rows(w,n)
            assert all(rows[0].bit_count()==6 for rows in sets)
            c=0
            for rows in assignments(sets,(1<<n)-1,[0]*n):
                incoming=[sum(((m>>v)&1)<<j for j,m in enumerate(rows)) for v in range(n)]
                assert all(m.bit_count()==6 for m in incoming)
                blanks=[((1<<n)-1)^(m|incoming[v]|1<<v) for v,m in enumerate(rows)]
                signature=components(blanks,n)
                counts[signature]+=1;c+=1
                out.write(str(i)+' '+' '.join(map(str,rows))+'\n')
            classes.append(c);print(i,c,flush=True)
    return dict(source_types=len(classes),counts=classes,orientations=sum(classes),
                blank_components={str(k):v for k,v in counts.items()})

if __name__=='__main__':
    print(json.dumps(audit(sys.argv[1],sys.argv[2])))
