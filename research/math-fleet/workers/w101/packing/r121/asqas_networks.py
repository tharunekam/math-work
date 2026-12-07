"""Deform the two published 34-oblong networks, including reflected subrectangles.

Search for a full prefix made from this variable network and 1--3 previously
verified squares. Every reported positive is checked with integer coordinates.
"""
import argparse
from collections import Counter, defaultdict, deque
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
import gzip
import io
from itertools import combinations
import json
from math import isqrt
from pathlib import Path
from urllib.request import urlopen
from zipfile import ZipFile

import numpy as np
from scipy.linalg import qr

from balance import check_box
from joint_networks import check_boards, interval_match, ranges

ATLAS_SHA = "0c408f42e723ca08274af8a11eaa22b0f1ad45b4"
ATLAS_RUN = 47491211169


def read_shard(i):
    url = (f"https://nightly.link/tharunekam/math-work/actions/runs/{ATLAS_RUN}/"
           f"w101-source-{i}-{ATLAS_SHA}.zip")
    with urlopen(url, timeout=120) as reply, ZipFile(io.BytesIO(reply.read())) as archive:
        with gzip.open(archive.open(f"net{i}.jsonl.gz"), "rt") as src:
            return [json.loads(line) for line in src]


def subrectangles(g):
    """All nontrivial rectangular unions have NW and SE tiles witnessing their extent."""
    result = set()
    for _, x, y, _, _ in g:
        for _, u, v, w, h in g:
            r, b = u+w, v+h
            if r <= x or b <= y: continue
            intersect = [(k, a, c, p, q) for k, a, c, p, q in g
                         if a < r and x < a+p and c < b and y < c+q]
            if not 1 < len(intersect) < len(g): continue
            if all(x <= a and a+p <= r and y <= c and c+q <= b
                   for k, a, c, p, q in intersect):
                result.add((len(intersect), x, y, r, b, tuple(sorted(t[0] for t in intersect))))
    return sorted(result)


def variants(start, cap):
    # Reflecting the whole 119x120 board preserves the same contact search.
    def canonical(g):
        return min(tuple(sorted((k, 119-x-w if a else x, 120-y-h if b else y, w, h)
                                for k, x, y, w, h in g)) for a in (0, 1) for b in (0, 1))
    first = canonical(start)
    seen, queue = {first}, deque([first])
    while queue:
        g = queue.popleft()
        yield g
        if len(seen) >= cap: continue
        for _, x, y, r, b, labels in subrectangles(g):
            for axis in (0, 1):
                v = canonical([(k, x+r-a-w if k in labels and axis == 0 else a,
                                y+b-c-h if k in labels and axis == 1 else c, w, h)
                               for k, a, c, w, h in g])
                if v not in seen:
                    seen.add(v); queue.append(v)
                if len(seen) >= cap: break
            if len(seen) >= cap: break


def segments(g, axis):
    # Distinct, disconnected collinear interfaces are independent integer cuts.
    edges = []
    for k, x, y, w, h in g:
        l, u, d, e = (x, x+w, y, y+h) if axis == 0 else (y, y+h, x, x+w)
        edges += [(l, d, e), (u, d, e)]
    hi = max(v for v, _, _ in edges)
    parent = list(range(len(edges)))
    def root(i):
        while i != parent[i]:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i
    for i, (v, a, b) in enumerate(edges):
        for j, (u, c, d) in enumerate(edges[:i]):
            if v == u and (v in (0, hi) or max(a,c) < min(b,d)):
                parent[root(j)] = root(i)
    cuts = sorted({(v, root(i)) for i,(v,_,_) in enumerate(edges)})
    at = {r: i for i, (_,r) in enumerate(cuts)}
    return [at[root(i)] for i in range(len(edges))], len(cuts)-2


def network(g):
    x, nx = segments(g, 0); y, ny = segments(g, 1)
    ribs = [(x[2*i], x[2*i+1], y[2*i], y[2*i+1]) for i in range(len(g))]
    dim = nx+ny
    d = np.zeros((len(g),dim+1)); z = np.zeros_like(d)
    eye = np.eye(dim+1); zero = np.zeros(dim+1)
    xs = [zero,*eye[:nx],eye[-1]]; ys = [zero,*eye[nx:nx+ny],eye[-1]]
    for i,(l,r,b,t) in enumerate(ribs):
        width, height = xs[r]-xs[l], ys[t]-ys[b]
        d[i], z[i] = width-height, width+height
    if dim > len(g): return None
    basis = qr(d[:,:dim].T,pivoting=True,mode="economic")[2][:dim]
    if np.linalg.matrix_rank(d[basis,:dim]) != dim: return None
    coef = np.linalg.solve(d[basis,:dim].T, z[:,:dim].T).T/2
    slope = z[:,-1]/2 - coef@d[basis,-1]
    return ribs,nx,ny,slope,np.abs(coef).sum(axis=1)


def additions(anchors, n, nboards):
    full = (1<<n)-1
    area = n*(n+1)*(n+2)//3
    rows = sorted((m, s) for m, (s, boxes) in anchors.items() if m <= full)
    by_count = defaultdict(int); by_size = defaultdict(lambda:defaultdict(int)); conflicts = [0]*n
    for i,(m,s) in enumerate(rows):
        bit = 1<<i; count = m.bit_count()
        by_count[count] |= bit; by_size[count][s] |= bit
        for k in range(m.bit_length()):
            if m>>k&1: conflicts[k] |= bit
    forbid = []
    for m,s in rows:
        f = 0
        while m:
            k = (m & -m).bit_length()-1; f |= conflicts[k]; m &= m-1
        forbid.append(f)
    def walk(level, count, used, blocked, left_area, selected):
        if level == 1:
            for s, available in by_size[count].items():
                gap = left_area-s*s
                if gap <= 0:continue
                side = isqrt(gap)
                if side*side != gap or side%2: continue
                pool = available & ~blocked
                while pool:
                    bit = pool & -pool; pool ^= bit
                    i = bit.bit_length()-1; m=rows[i][0]
                    yield side, full ^ (used|m), selected+[m]
            return
        for c in range(max(1,count-16*(level-1)), min(16,count-7*(level-1))+1):
            pool=by_count[c] & ~blocked
            while pool:
                bit=pool & -pool; pool ^= bit; i=bit.bit_length()-1
                m,s=rows[i]
                yield from walk(level-1,count-c,used|m,
                                blocked|forbid[i]|((1<<(i+1))-1),left_area-s*s,selected+[m])
    yield from walk(nboards,n-34,0,0,area,[])


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--panel",type=int,choices=[0,1],required=True)
    parser.add_argument("--variants",type=int,default=280)
    parser.add_argument("--max-anchors",type=int,default=3)
    parser.add_argument("--ms",type=int,default=12000)
    parser.add_argument("--maximum-models",type=int,default=300)
    args=parser.parse_args()
    figure=json.loads(Path(__file__).with_name("asqas34-figure6.json").read_text())["figures"][args.panel]
    models=[]
    for g in variants(figure["tiles"],args.variants):
        check_box(119,120,g)
        topo=network(g)
        if topo is not None:models.append(topo)
    anchors={}
    with ThreadPoolExecutor(max_workers=4) as pool:
        for shard in pool.map(read_shard,range(4)):
            for raw,side,_,_,geometry in shard:
                m=int(raw)
                if m.bit_length()<=34+16*args.max_anchors:anchors[m]=(side,geometry)
    print(json.dumps({"panel":figure["panel"],"networks":len(models),"anchors":len(anchors)}),flush=True)
    counts=Counter()
    for n in range(41,35+16*args.max_anchors):
        if n%4==1:continue
        @lru_cache(None)
        def template_domains(side):
            out=[]
            for i,topo in enumerate(models):
                b=ranges(topo,side,n)
                if all(lo<=hi for lo,hi in b):out.append((i,b))
            return out
        for a in range(1,args.max_anchors+1):
            if not 7*a<=n-34<=16*a:continue
            for side,res,subset in additions(anchors,n,a):
                counts["complementary_inventories"]+=1
                labels=[k for k in range(1,n+1) if res>>(k-1)&1]
                for i,b in template_domains(side):
                    if not interval_match(b,n,labels):continue
                    counts["matching"]+=1
                    if counts["matching"]>args.maximum_models:continue
                    status,wit=check_boards([(models[i],side)],n,args.ms,labels,free_cuts=True)
                    counts[status]+=1
                    event={"n":n,"panel":figure["panel"],"layout":i,"side":side,"known":[str(m) for m in subset],"status":status}
                    if wit:
                        boards=wit+[anchors[m] for m in subset]
                        assert sorted(p[0] for _,g in boards for p in g)==list(range(1,n+1))
                        for s,g in boards:check_box(s,s,g)
                        event["squares"]=boards
                    print(json.dumps(event),flush=True)
                    if wit:return
        print(json.dumps({"n":n,**counts}),flush=True)
    print(json.dumps({"summary":dict(counts)}),flush=True)

if __name__=="__main__":main()
