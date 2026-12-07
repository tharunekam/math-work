"""Check a seven-colouring-family certificate for every seven-vertex K4-free graph.

Finite graphs are extended one vertex at a time. For each extension the
certificate provides a permutation into an explicit representative. The checker
uses that permutation directly, independently of how representatives were found.
"""
import argparse
import gzip
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
import json
from pathlib import Path
from typing import Iterable


def partitions(prefix: tuple[int, ...] = (0,)) -> Iterable[tuple[int, ...]]:
    if len(prefix) == 7:
        yield prefix
        return
    for c in range(min(max(prefix) + 2, 4)):
        yield from partitions(prefix + (c,))


vertices = range(7)
pairs = list(combinations(vertices, 2))
lex_edge = {p: 1 << i for i, p in enumerate(pairs)}
def complete(s):
    return sum(lex_edge[p] for p in combinations(s, 2))

colours = list(partitions())
proper_edge = [sum(1 << i for i,c in enumerate(colours) if c[x] != c[y]) for x,y in pairs]
all_colours = (1 << len(colours)) - 1
three = sum(1 << i for i,c in enumerate(colours) if max(c) < 3)
spare = [sum(1 << i for i,c in enumerate(colours) if len({c[v] for v in vertices if s >> v & 1}) < 4)
         for s in range(128)]
triangles = [(complete(t),sum(1<<u for u in t)) for t in combinations(vertices,3)]



def stable_family(E):
    good = all_colours
    for i, comparison in enumerate(proper_edge):
        if E >> i & 1:
            good &= comparison
    tris=[m for q,m in triangles if E&q == q]
    allowed={s for s in range(128) if not any(s&t == t for t in tris)}
    maximal=sorted(s for s in allowed if all(s | (1 << v) not in allowed for v in vertices if not s>>v & 1))
    examples={sum(1 << j for j,s in enumerate(maximal) if not spare[s] >> i & 1):i
              for i in range(len(colours)) if good >> i & 1}
    minimal=sorted(b for b in examples if not any(c!=b and c&b==c for c in examples))
    if 0 in examples:
        return [examples[0]]*7
    for choices in combinations_with_replacement(minimal,7):
        if all(sum(b>>j & 1 for b in choices) <= 2 for j in range(len(maximal))):
            return [examples[b] for b in choices]
    return None


def bit(i, j):
    if i > j:
        i, j = j, i
    return 1 << (j*(j-1)//2+i)


def edge(E, i, j):
    return i != j and bool(E & bit(i,j))


def relabel(n, E, p):
    return sum(bit(i,j) for i,j in combinations(range(n),2) if edge(E,p[i],p[j]))


@lru_cache(maxsize=15000)
def canonical(n, E):
    verts=range(n)
    nb=[tuple(w for w in verts if edge(E,v,w)) for v in verts]
    label=[len(adj) for adj in nb]
    while True:
        sig=[(label[v],tuple(sorted(label[w] for w in nb[v]))) for v in verts]
        order={s:k for k,s in enumerate(sorted(set(sig)))}
        nxt=[order[s] for s in sig]
        if len(set(nxt))==len(set(label)):
            break
        label=nxt
    groups=[[v for v in verts if nxt[v]==j] for j in range(len(set(nxt)))]
    return min((relabel(n,E,p),p)
               for blocks in product(*(permutations(c) for c in groups))
               for p in [sum(blocks,())])


def as_seven_lex(E):
    return sum(1<<k for k,(u,v) in enumerate(combinations(range(7),2)) if edge(E,u,v))


def final_witness(E):
    for q in combinations(range(7),4):
        if all(edge(E,i,j) for i,j in combinations(q,2)):
            return {'four':q}
    for f in colours:
        if max(f)<3 and all(not edge(E,i,j) or f[i]!=f[j] for i,j in combinations(range(7),2)):
            return {'three':f}
    family=stable_family(as_seven_lex(E))
    if family is None:
        raise ValueError(f'No seven-colouring family for {E}')
    return {'family':[colours[i] for i in family]}


def make():
    levels=[[0]]
    transitions=[]
    for n in range(7):
        table=[]
        tip=n*(n-1)//2
        for E in levels[-1]:
            table.append([canonical(n+1,E|(s<<tip)) for s in range(1<<n)])
        reps=sorted({T for row in table for T,_ in row})
        idx={T:i for i,T in enumerate(reps)}
        transitions.append([[(idx[T],p) for T,p in row] for row in table])
        levels.append(reps)
    return {'levels':levels,'transitions':transitions,'witnesses':[final_witness(H) for H in levels[-1]]}


def check(cert):
    levels=cert['levels']
    assert len(levels)==8 and levels[0]==[0] and len(cert['transitions'])==7
    for n,table in enumerate(cert['transitions']):
        assert len(table)==len(levels[n])
        for mask,row in zip(levels[n],table):
            assert len(row)==1<<n
            for s,(j,p) in enumerate(row):
                assert 0<=j<len(levels[n+1]) and sorted(p)==list(range(n+1))
                assert levels[n+1][j]==relabel(n+1,mask|(s<<(n*(n-1)//2)),p)
    assert len(cert['witnesses'])==len(levels[7])
    stats={'four':0,'three':0,'family':0}
    pairs=list(combinations(range(7),2))
    for E,proof in zip(levels[7],cert['witnesses']):
        tag, = proof
        stats[tag]+=1
        if tag=='four':
            q=proof[tag]
            assert len(q)==len(set(q))==4 and all(0<=v<7 for v in q)
            assert all(edge(E,v,w) for v,w in combinations(q,2))
            continue
        fs=proof[tag] if tag=='family' else [proof[tag]]
        assert tag in ('family','three') and len(fs)==(7 if tag=='family' else 1)
        for f in fs:
            assert len(f)==7 and all(0<=v<(4 if tag=='family' else 3) for v in f)
            assert all(not edge(E,v,w) or f[v]!=f[w] for v,w in pairs)
        if tag=='three':
            continue
        for s in range(128):
            verts=[v for v in range(7) if s>>v & 1]
            if any(edge(E,i,j) and edge(E,i,k) and edge(E,j,k) for i,j,k in combinations(verts,3)):
                continue
            assert sum(len({f[i] for i in verts})==4 for f in fs)<=2
    orbit=[]
    for r in range(7):
        subset={(r+i)%7 for i in (0,1,3,4)}
        assert all(any((i-j)%7 in (1,6) for i,j in combinations(t,2)) for t in combinations(subset,3))
        orbit.append(subset)
    cycle_edges={(i,j) for i,j in pairs if (i-j)%7 not in (1,6)}
    normalized=[f for f in colours if all(f[i]!=f[j] for i,j in cycle_edges)]
    assert len(normalized)==7 and all(sum(len({f[i] for i in s})==4 for s in orbit)==2 for f in normalized)
    return {'catalogue_sizes':list(map(len,levels)),'witness_counts':stats,
            'sharpness':{'cycle_complement_colourings_up_to_renaming':len(normalized),
                         'triangle_free_subsets':len(orbit),'rainbow_per_colouring':2}}


if __name__=='__main__':
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument('certificate',type=Path)
    args.add_argument('--generate',action='store_true')
    opts=args.parse_args()
    if opts.generate:
        cert=make()
        raw=(json.dumps(cert,separators=(',',':'))+'\n').encode()
        if opts.certificate.suffix=='.gz':
            opts.certificate.write_bytes(gzip.compress(raw,mtime=0))
        else:
            opts.certificate.write_bytes(raw)
    if not __debug__:
        raise RuntimeError('verification requires Python assertions enabled')
    if opts.certificate.suffix=='.gz':
        with gzip.open(opts.certificate,'rt') as f:
            cert=json.load(f)
    else:
        cert=json.loads(opts.certificate.read_text())
    print(json.dumps(check(cert),sort_keys=True))
