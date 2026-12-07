"""Exact finite audits of rare gap-word counts, including the full ambient row."""
from collections import Counter
from itertools import combinations_with_replacement
from pathlib import Path
import hashlib
import json


def gaps(a):
    return {y-x for x in a for y in a if x<y}


def paths(a):
    E=gaps(a)
    signed=E|{-d for d in E}
    first={d:{e for e in E if e+d in E} for d in signed}
    signs=Counter()
    zero_corner=0
    path_count=0
    for a0 in a:
        for b in a:
            if b>=a0:
                continue
            for c in a:
                if c>=a0 or c==b:
                    continue
                for d in a:
                    if d<=b or d==a0:
                        continue
                    u,v=b-c,d-a0
                    assert first[u]&first[v]=={a0-b}
                    signs['%s,%s'%('+' if u>0 else '-', '+' if v>0 else '-')]+=1
                    zero_corner+=int(c==d)
                    path_count+=1
    intervals={y-x:(x,y) for x in a for y in a if x<y}
    types=Counter()
    for s,(p,hp) in intervals.items():
        for t,(q,hq) in intervals.items():
            got={e for e in first[s] if e+s+t in E}
            if hp<q or hq<p:
                expected={q-hp if hp<q else p-hq}
                typ='separated'
            elif hq==p:
                expected={x-hp for x in a if x>hp}
                typ='reverse_chain'
            elif hp==q:
                expected={p-x for x in a if x<p}
                typ='forward_chain'
            else:
                expected=set()
                typ='overlap'
            assert got==expected,(s,t,p,q,got,expected)
            types[typ]+=1
    return dict(ordinary_path_count=path_count,signed_directions=dict(signs),
                permitted_zero_fourth=zero_corner,all_ordered_native_pairs=dict(types))


def check(core, extend):
    n=len(core)
    X=max(core)-min(core)
    L=max(n,(32*(X+1)+n-1)//n)
    a=core+[8*X+31] if extend else core
    triples=[sum(t) for t in combinations_with_replacement(a,3)]
    assert len(set(triples))==len(triples)
    E=gaps(core)
    D=gaps(a)
    diff=Counter(v-u for u in E for v in E if u<v)
    assert max(diff.values())<=4*n
    bit_E=sum(1<<x for x in E)
    bit_D=sum(1<<x for x in D)
    mask=(1<<L)-1

    def word(bits,t):
        return (bits>>t if t>=0 else bits<<-t)&mask

    starts=[t for t in range(1-L,X+1) if word(bit_E,t).bit_count()>2*n]
    assert 80*len(starts)>=n**3
    rare={word(bit_D,t):0 for t in starts}
    for t in range(1-L,max(D)+1):
        w=word(bit_D,t)
        if w in rare:
            rare[w]+=1
    assert rare and set(rare.values())=={1}
    assert 80*len(rare)>=n**3
    return dict(core_size=n,ambient=len(a),diameter=X,L=L,
                max_finite_overlap=max(diff.values()),heavy_starts=len(starts),
                distinct_certified_rare=len(rare),actual_multiplicities=dict(Counter(rare.values())))


if __name__=='__main__':
    row=[0,6,14,23,47,68,120,252,324,540,941,1556,2027,2723,3128,3746,4860,5586,6582,7826]
    print(json.dumps(dict(sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                          path_audit=paths(row),
                          rows=[check(row[:n],ext) for n in (16,18,20) for ext in (False,True)]),indent=2))
