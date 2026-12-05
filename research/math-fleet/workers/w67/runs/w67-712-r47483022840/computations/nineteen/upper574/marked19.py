"""Canonical marked 17→16 deletions for the two-maximal-deletion construction."""
import argparse,itertools,json,time,hashlib,gzip,collections,random
from pathlib import Path
import pynauty
from functools import lru_cache

@lru_cache(None)
def tuples(n,k):return list(itertools.combinations(range(n),k))
@lru_cache(None)
def positions(n,k):return {t:i for i,t in enumerate(tuples(n,k))}
def pack(n,k,edges):return sum(1<<positions(n,k)[tuple(sorted(e))] for e in edges)
def make_graph(n,edges):
    a=[[] for _ in range(n)]
    for j,t in enumerate(edges,n):
        for v in t:a[v].append(j)
        a.append(t)
    return pynauty.Graph(len(a),adjacency_dict=dict(enumerate(a)),
        vertex_coloring=[set(range(n)),set(range(n,len(a)))])
def relabel(n,edges):
    g=make_graph(n,edges)
    new_to_old=pynauty.canon_label(g)[:n]
    assert sorted(new_to_old)==list(range(n))
    inv=[0]*n
    for j,v in enumerate(new_to_old):inv[v]=j
    family=pack(n,3,([inv[v] for v in t] for t in edges))
    return family,inv
def sanity():
    rnd=random.Random(571982)
    for n in (5,7,12,16):
        t=tuples(n,3)
        e=rnd.sample(t,max(1,len(t)*2//3))
        key,_=relabel(n,e)
        for _ in range(3):
            p=rnd.sample(range(n),n);ee=sorted(tuple(sorted(p[v] for v in t)) for t in e)
            if relabel(n,ee)[0]!=key:raise ValueError("noncanonical relabel")
def marked(base,row):
    n=17;edges=[t for j,t in enumerate(tuples(n,3)) if (base>>j)&1]
    for u in range(n):
        core=[tuple(v-(v>u) for v in t) for t in edges if u not in t]
        if not 325<=len(core)<=335:continue
        key,pi=relabel(n-1,core)
        link=pack(16,2,([pi[v-(v>u)] for v in t if v!=u] for t in edges if u in t))
        assert link.bit_count()+key.bit_count()==405
        yield [format(key,"x"),row,u,format(link,"x"),pi]
if __name__=="__main__":
 p=argparse.ArgumentParser()
 p.add_argument("--first",type=int,default=0);p.add_argument("--past-last",type=int,default=2028)
 p.add_argument("--out",type=Path,default=Path("marked-17.jsonl.gz"))
 opt=p.parse_args()
 raw=Path("published17masks.txt").read_bytes()
 assert hashlib.sha256(raw).hexdigest()=="935c22a6eead9f9cca6005f0f07776b749cda76624d94378fb517b03faf745d8"
 rows=[int(i) for i in raw.splitlines()]
 sanity();t=time.monotonic();count=0
 with opt.out.open("wb") as dest,gzip.GzipFile(fileobj=dest,mode="wb",mtime=0) as gz:
    for row in range(opt.first,opt.past_last):
        for record in marked(rows[row],row):
            gz.write((json.dumps(record,separators=(",",":"))+"\n").encode());count+=1
        if row==opt.first or row%100==99:
            print(json.dumps({"through":row,"eligible_markings":count,"elapsed_seconds":round(time.monotonic()-t,3)}),flush=True)
