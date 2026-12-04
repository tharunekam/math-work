"""Independent rank-one certificates using quotient coordinates and greedy proper colors."""
import itertools
import json
import math
from pathlib import Path


def antipode(v):
    return tuple(-i for i in v)


def canonical(v):
    return min(v, antipode(v))


def subset_sums(vs):
    z = (0, 0, 0, 0)
    ss = {z}
    for v in vs:
        nxt = {tuple(a + b for a, b in zip(v, s)) for s in ss}
        ss |= nxt
    return ss


def graph(row):
    def project(v):
        return tuple(row[4] * v[i] - row[i] * v[4] for i in range(4))
    units = [project(tuple(int(i==j) for i in range(5))) for j in range(5)]
    if len(subset_sums(units)) != 32:
        return None
    blocked = {canonical(e) for e in units} | {(0,0,0,0)}
    vs = sorted({canonical(project(v)) for v in itertools.product((-1,0,1),repeat=5)
                 if sum(i != 0 for i in v) % 2} - blocked)
    # For two exterior vectors to be compatible, each remaining four-set of
    # basis columns must admit a repeated subset sum when both vectors are adjoined.
    basespans = [subset_sums(T) for T in itertools.combinations(units, 4)]
    # Build all six-set subset sums from the 16 already computed, by vector addition.
    edges = [set() for _ in vs]
    for i,x in enumerate(vs):
        for j in range(i):
            y=vs[j];total=tuple(a+b for a,b in zip(x,y))
            for ss in basespans:
                e = set(ss)
                for v in (x,y,total):
                    e.update(tuple(a+b for a,b in zip(v,s)) for s in ss)
                if len(e)==64:break
            else:
                edges[i].add(j);edges[j].add(i)
    return vs,edges


def color(edges):
    colors = {}
    while len(colors)<len(edges):
        todo = [i for i in range(len(edges)) if i not in colors]
        used = {i:{colors[j] for j in edges[i] if j in colors} for i in todo}
        i = max(todo,key=lambda j:(len(used[j]),len(edges[j]),-j))
        colors[i]=next(k for k in itertools.count() if k not in used[i])
    return [colors[i] for i in range(len(edges))]


def main():
    certs=[]
    for r in itertools.combinations_with_replacement(range(4),5):
        if max(r)<2 or math.gcd(*r)!=1 or sum(r)%2:continue
        result=graph(r)
        if result is None:continue
        vs,edges=result
        c=color(edges)
        for i,adj in enumerate(edges):
            assert all(c[i]!=c[j] for j in adj)
        print(''.join(map(str,r)),len(vs),max(c)+1,flush=True)
        assert max(c)<12, 'proper color certificate uses too many colors'
        certs.append({'row':r,'vertices':vs,'colors':c})
    assert len(certs)==18
    Path(__file__).with_name('rank_one_colors.json').write_text(json.dumps(certs,separators=(',',':'))+'\n')

if __name__=='__main__':main()
