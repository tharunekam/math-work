"""Check complete prefixes and small geometric complements in a verified square atlas."""
import argparse
from collections import Counter
from functools import lru_cache
import gzip
import json
from math import isqrt
from pathlib import Path
import subprocess

from asqas_networks import read_shard
from balance import check_box


def select_masks(atlas,n,budget):
    full=(1<<n)-1
    rows=[(mask,side) for mask,side in atlas.items() if mask<full]
    size=len(rows);width=(size+7)//8
    minimum=min((m.bit_count() for m,s in rows),default=n+1)
    packed=[bytearray(width) for k in range(n)]
    for i,(m,s) in enumerate(rows):
        v=m;b=i//8;q=1<<(i%8)
        while v:
            l=v&-v;packed[l.bit_length()-1][b]|=q;v^=l
    pools=[int.from_bytes(b,"little") for b in packed]
    del packed
    nodes=0;capped=False
    @lru_cache(maxsize=600)
    def incompatible(idx):
        m=rows[idx][0];out=0
        while m:
            bit=m&-m;out|=pools[bit.bit_length()-1];m^=bit
        return out
    def go(todo,active,minimum_depth):
        nonlocal nodes,capped
        if not todo:return []
        if not minimum_depth and todo in atlas:return [todo]
        if todo.bit_count()<2*minimum:return None
        if nodes>=budget:capped=True;return None
        nodes+=1
        opts=None;best=size+1;words=todo
        while words:
            b=words&-words;p=active&pools[b.bit_length()-1]
            c=p.bit_count()
            if c==0:return None
            if c<best:opts,best=p,c
            words^=b
        while opts and not capped:
            bit=opts&-opts;opts^=bit;idx=bit.bit_length()-1
            mask=rows[idx][0]
            child=go(todo^mask,active&~incompatible(idx),False)
            if child is not None:return [mask,*child]
        return None
    return go(full,(1<<size)-1,True),nodes,capped

def parserows(paths):
    for path in paths:
        with gzip.open(path,"rt",encoding="utf8") as inp:
            for line in inp:
                mask,side,source,boxes=json.loads(line)
                yield int(mask),side,boxes

def main():
    p=argparse.ArgumentParser();p.add_argument("--src",required=True);p.add_argument("--pack",required=True)
    p.add_argument("--from-n",type=int,default=39);p.add_argument("--to-n",type=int,default=72)
    p.add_argument("--nodes",type=int,default=150000);p.add_argument("--geometry-cases",type=int,default=40)
    p.add_argument("--geometry-nodes",type=int,default=500000)
    a=p.parse_args();assert 39<=a.from_n<=a.to_n<=96
    files=sorted(Path(a.src).rglob("square-*.jsonl.gz"))
    atlas={};novel=set()
    def add(m,s,boxes,novel_source):
        if m.bit_length()>a.to_n:return
        if m in atlas:return
        atlas[m]=s
        if novel_source:novel.add(m)
    for j in range(4):
        for text,s,_,_,boxes in read_shard(j):add(int(text),s,boxes,False)
    for m,s,boxes in parserows(files):add(m,s,boxes,True)
    print(json.dumps({"N":[a.from_n,a.to_n],"all_masks":len(atlas),"added":len(novel),"files":len(files)}),flush=True)
    def witness(n,masks,residual=None):
        wanted=set(masks);boards=[]
        for m,s,g in parserows(files):
            if m in wanted:wanted.remove(m);boards.append((s,g))
            if not wanted:break
        if wanted:
            for j in range(4):
                for txt,s,_,_,g in read_shard(j):
                    m=int(txt)
                    if m in wanted:wanted.remove(m);boards.append((s,g))
                if not wanted:break
        assert not wanted
        if residual is not None:boards.append(residual)
        assert len(boards)>=2 and sorted(p[0] for _,g in boards for p in g)==list(range(1,n+1))
        for s,g in boards:check_box(s,s,g)
        print(json.dumps({"n":n,"squares":boards}),flush=True)
    candidates=[]
    for n in range(a.from_n,a.to_n+1):
        if n%4==1:continue
        full=(1<<n)-1;area=n*(n+1)*(n+2)//3
        for m in novel:
            q=n-m.bit_count()
            if not 7<=q<=30 or m>full:continue
            gap=area-atlas[m]**2
            if gap<=0:continue
            s=isqrt(gap);missing=full^m
            if s*s==gap and s%2==0 and s>missing.bit_length():
                candidates.append((q,n,s,missing,m))
        ans,nodes,capped=select_masks(atlas,n,a.nodes)
        print(json.dumps({"n":n,"nodes":nodes,"capped":capped}),flush=True)
        if ans:witness(n,ans);return
    print(json.dumps({"fixed_complements":len(candidates),"size_histogram":dict(Counter(q for q,*_ in candidates))}),flush=True)
    for q,n,s,m,anchor in sorted(candidates)[:a.geometry_cases]:
        labels=[k for k in range(1,n+1) if m>>(k-1)&1]
        output=subprocess.check_output([a.pack,str(s),str(a.geometry_nodes),*map(str,labels)],text=True).splitlines()
        print(json.dumps({"n":n,"side":s,"remaining":q,"mask":str(m),"anchor":str(anchor),"search":output[0]}),flush=True)
        if output[0].startswith("WITNESS"):
            boxes=[list(map(int,l.split())) for l in output[1:]]
            witness(n,[anchor],(s,boxes));return

if __name__=="__main__":main()
