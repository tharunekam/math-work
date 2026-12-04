"""Finite square tiling model with variable diagonal-periodic patterns; all solutions expand to physical boards."""
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import argparse,json

def fp(r,c,a,b): return {(r+a,c+i) for i in range(3)}|{(r+i,c+b) for i in range(3)}
def fold(t,p,a): return t if t<a else a+(t-a)%p
def quarter(n,r,c,a,b):
    k=n-3
    if 2*r<=k and 2*c<=k: return r,c,a,b
    if 2*r<=k and 2*c>k: return k-c,r,2-b,a
    if 2*r>k and 2*c>k: return k-r,k-c,2-a,2-b
    return c,k-r,b,2-a

def key(n,p,corner,diagonal,center,r,c,a,b,symmetry):
    K=n-3
    if symmetry:
        q=0; r,c,a,b=quarter(n,r,c,a,b)
    else:
        bot=2*r>K; right=2*c>K; q=2*bot+right
        if bot:r=K-r;a=2-a
        if right:c=K-c;b=2-b
    m=min(r,c); d=abs(r-c); k=K//2-max(r,c)
    return(q,r>c,fold(m,p,corner),fold(d,6,diagonal),min(k,center),a,b)

def sequential(f,xs,k,new):
    last=[]
    for x in xs:
        curr=[new() for i in range(min(k,len(last)+1))]
        if k==0: f.append((-x,));continue
        f.append((-x,curr[0]))
        f.extend((-u,v) for u,v in zip(last,curr))
        f.extend((-x,-u,v) for u,v in zip(last,curr[1:]))
        if len(last)==k:f.append((-x,-last[-1]))
        last=curr

def build(n,p,corner,diagonal,center,symmetry,allowed_holes=None):
    import hashlib
    if symmetry: assert n%2==0
    raw=defaultdict(list); tileids={}; tiles={}
    for r in range(n-2):
        for c in range(n-2):
            for a in (0,2):
                for b in (0,2):
                    k=key(n,p,corner,diagonal,center,r,c,a,b,symmetry)
                    idx=tileids.setdefault(k,len(tileids)+1)
                    tiles.setdefault(idx,[]).append((r,c,a,b))
                    for s in fp(r,c,a,b):raw[s].append(idx)
    positive=defaultdict(list);negative=set()
    for loc,ids in raw.items():
        cnt=Counter(ids)
        for x,w in cnt.items():
            if w>1:negative.add((-x,))
        ids=sorted(cnt)
        for i,j in combinations(ids,2):negative.add((-i,-j))
        positive[tuple(ids)].append(loc)
    budget=n*n-5*((n*n-12)//5) if allowed_holes is None else allowed_holes
    denom=4 if symmetry else 1
    free=0
    def new():
        nonlocal free
        free+=1
        return free+len(tileids)
    clauses=sorted(negative);hvars=[]
    for ids,locs in positive.items():
        if len(locs)%denom:raise ValueError((ids,len(locs),denom))
        if len(locs)>budget:clauses.append(ids);continue
        x=new();clauses.append(ids+(x,));hvars.extend([x]*(len(locs)//denom))
    sequential(clauses,hvars,budget//denom,new)
    return len(tileids)+free,clauses,tiles
def audit(n,tiles,ans,allowed_holes=None):
    active=[t for i,v in tiles.items() if i in ans for t in v]; covered=set()
    for t in active:
        s=fp(*t)
        assert not (s & covered)
        covered.update(s)
    holes=[(i,j) for i in range(n) for j in range(n) if (i,j) not in covered]
    assert len(holes)<=(n*n-5*((n*n-12)//5) if allowed_holes is None else allowed_holes) and n*n==5*len(active)+len(holes)
    return active,holes
if __name__=='__main__':
    import subprocess,time
    ap=argparse.ArgumentParser(); ap.add_argument('n',type=int);ap.add_argument('--period',type=int,default=15);ap.add_argument('--corner',type=int,default=6);ap.add_argument('--diagonal',type=int,default=6);ap.add_argument('--center',type=int,default=4);ap.add_argument('--sym',action='store_true');ap.add_argument('--seconds',type=int,default=40);ap.add_argument('--holes',type=int,default=None)
    a=ap.parse_args(); h='t%d-p%d-x%d-%d-%d-%d'%(a.n,a.period,a.corner,a.diagonal,a.center,a.sym)
    if a.holes is not None: h+='-h'+str(a.holes)
    m,f,tiles=build(a.n,a.period,a.corner,a.diagonal,a.center,a.sym,a.holes)
    dest=Path(h+'.cnf');dest.write_text('p cnf %d %d\n'%(m,len(f))+''.join(' '.join(map(str,c))+' 0\n' for c in f))
    cad='/workspace/scratch/993f2fea07fd/lean-env/lean-4.33.1-linux/bin/cadical'; st=time.time()
    r=subprocess.run([cad,'-q','-t',str(a.seconds),str(dest)],stdout=subprocess.PIPE,text=True)
    print(h,m,len(f),len(tiles),r.returncode,round(time.time()-st,2),flush=True)
    if r.returncode==10:
        ans=set(int(x) for l in r.stdout.splitlines() if l.startswith('v ') for x in l[2:].split() if int(x)>0)
        sel,holes=audit(a.n,tiles,ans,a.holes)
        Path(h+'-witness.json').write_text(json.dumps({'n':a.n,'active_classes':sorted(ans & set(tiles)),'tiles':sel,'holes':holes},separators=(',',':')))
        print('witness',len(sel),holes)
