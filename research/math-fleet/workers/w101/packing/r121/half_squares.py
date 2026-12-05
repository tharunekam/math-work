"""Tile both halves of a square using independent solves and published oblong replacements."""
from collections import defaultdict,Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from itertools import combinations
from math import isqrt
from pathlib import Path
from urllib.request import urlopen
import argparse,json,re
from balance import build_pool,check_box
from bouwkamp import CODES,DIGEST,decode
from complements import load_catalog
from lift import exact_cover,families
from pinwheels import guillotine

JANDHYALA='https://raw.githubusercontent.com/jvvk/mathematics/65e55f086534f1d724f07339e60a8eb104930695/almost-square-tilings/verify/'
def load_oblongs(cap):
    # Jandhyala, Almost-square tilings, v4. Each file is git-pinned, SHA-256
    # checked against its release manifest, then checked geometrically.
    manifest=urlopen(JANDHYALA+'SHA256SUMS',timeout=45).read().decode().splitlines()
    jobs=[]
    for line in manifest:
        digest,path=line.split()
        mt=re.fullmatch(r'out/(?:fill|small)/n(\d+)\.txt',path)
        if mt and int(mt.group(1))<=cap:jobs.append((int(mt.group(1)),digest,path))
    def get(job):
        n,digest,path=job
        raw=urlopen(JANDHYALA+path,timeout=45).read()
        if sha256(raw).hexdigest()!=digest:raise ValueError(path)
        parts=[]
        for ln in raw.decode().splitlines():
            words=ln.split()
            if len(words)==5 and all(w.isdecimal() for w in words):
                k,w,h,x,y=map(int,words);parts.append((k,y,x,h,w))
        check_box(n,n+1,parts)
        if len(set(k for k,*_ in parts))!=len(parts):raise ValueError(path)
        return n,parts
    out=defaultdict(list)
    for n,g in ThreadPoolExecutor(max_workers=4).map(get,jobs):out[n].append(g)
    for row in json.loads(Path(__file__).with_name('prefix-dissection-data.json').read_text())['prefixes']:
        n=row['side'];g=row['tiles']
        if n<=cap:check_box(n,n+1,g);out[n].append(g)
    return out

def half_squares(solver,cap,order_bound,leaf_bound,budget):
    half=defaultdict(dict);squares={}
    def add(s,g):
        labels=sorted(b[0] for b in g)
        if not labels or min(labels)<1 or max(labels)>cap or len(set(labels))!=len(labels):return
        mask=sum(1<<(k-1) for k in labels)
        if mask in half[s]:return
        check_box(s,2*s,g);half[s][mask]=g
    pool=build_pool(solver,cap,load_catalog())
    patches=defaultdict(list)
    for (parent,s,labels),g in pool.items():
        if len(set(labels))!=len(labels):continue
        if parent:patches[parent].append(g)
        else:squares[sum(1<<(k-1) for k in labels)]=(s,g)
    del pool
    for k,rows in load_oblongs(cap).items():patches[k].extend(rows)
    # Each arm is k wide and 2k tall; the join at height k-1 can be replaced
    # with an arbitrary tiling of either original oblong.
    for k in range(2,cap+1):
        top=[[(k-1,0,0,k,k-1)]]+[[(v,y,x,h,w) for v,x,y,w,h in g] for g in patches[k-1]]
        bot=[[(k,0,0,k,k+1)],*patches[k]]
        for a in top:
            la={p[0] for p in a}
            for b in bot:
                if any(p[0] in la for p in b):continue
                add(k,a+[(v,x,y+k-1,w,h) for v,x,y,w,h in b])
    print('substituted half-boards',sum(map(len,half.values())),flush=True)
    layers,recover,_=guillotine(cap,leaf_bound,3*cap,75000)
    for layer in layers:
        for w,h,m in layer:
            if h==2*w:add(w,recover(w,h,m))
    del layers
    # Source squared rectangles near either orientation of 1:2. Their cut
    # graphs are rerun with a 1:2 boundary and |width-height|=1 on each tile.
    raw=urlopen(CODES,timeout=45).read();assert sha256(raw).hexdigest()==DIGEST
    graphs=0
    for line in raw.decode().splitlines():
        order=int(line.split(',')[0].split()[1])
        if order>order_bound:continue
        _,w,h,g=decode(line)
        if 100*abs(2*min(w,h)-max(w,h))>22*max(w,h):continue
        if w>h:g=[(k,y,x,hh,ww) for k,x,y,ww,hh in g];w,h=h,w
        graphs+=1
        for s,lab,boxes in families(w,g,cap,height_multiple=2):add(s,boxes)
    print('network-count',graphs,'checked-halves',sum(map(len,half.values())),flush=True)
    hits=0
    for s,forms in half.items():
        masks=list(forms)
        for i,m in enumerate(masks):
            for q in masks[i+1:]:
                if m&q:continue
                full=m|q
                if full in squares:continue
                squares[full]=(s,m,q)
                hits+=1
    print('new-squares',hits,'union',len(squares),flush=True)
    for n in range(39,cap+1):
        if n%4==1:continue
        selected,nodes,capped=exact_cover(squares,n,budget)
        row={'n':n,'nodes':nodes,'capped':capped}
        if selected:
            boards=[]
            for mask in selected:
                v=squares[mask]
                if len(v)==2:ss,gg=v
                else:
                    s,m,q=v;ss=2*s;gg=half[s][m]+[(k,x+s,y,w,h) for k,x,y,w,h in half[s][q]]
                check_box(ss,ss,gg);boards.append((ss,gg))
            assert sorted(c[0] for s,bb in boards for c in bb)==list(range(1,n+1)) and len(boards)>=2
            row['witness']=boards
        print(json.dumps(row),flush=True)
        if selected:return

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('solver');p.add_argument('--cap',type=int,default=92)
    p.add_argument('--order',type=int,default=14);p.add_argument('--leaves',type=int,default=18)
    p.add_argument('--nodes',type=int,default=180000);a=p.parse_args()
    half_squares(a.solver,a.cap,a.order,a.leaves,a.nodes)
