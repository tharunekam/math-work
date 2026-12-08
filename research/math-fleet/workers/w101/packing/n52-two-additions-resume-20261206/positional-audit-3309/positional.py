"""Necessary exact positional scanline filter for W101 residuals.
Each label other than the tested tile is allocated to prefix, suffix, or neither,
with either of its two possible lengths. Other runs are relaxed here; the prior
joint-inventory mask is intersected separately. No full-domain exclusions.
"""
import collections, functools, hashlib, itertools, json, pathlib, sys, zipfile, time
import numpy as np
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parent))
from section_support_v1 import Filter, board_without, tiles, runs, gitblob

class Positional(Filter):
    def __init__(self, labels, side):
        super().__init__(labels); self.side=side; self.dp=[]
        lim=(1<<(side+1))-1
        for k in self.labels:
            d=[0]*(side+1);d[0]=1
            for j in self.labels:
                if j==k: continue
                e=d.copy()
                for p,s in enumerate(d):
                    if not s:continue
                    e[p]|=((s<<j)|(s<<(j+1)))&lim
                    if p+j<=side:e[p+j]|=s
                    if p+j+1<=side:e[p+j+1]|=s
                d=e
            self.dp.append(d)
    @functools.lru_cache(None)
    def starts(self, i, w, length):
        # p + w + q = length; dp[p] contains exactly reachable q.
        return tuple(p for p in range(max(0,length-w+1)) if self.dp[i][p]>>(length-w-p)&1)
    @functools.lru_cache(None)
    def pattern(self, rr):
        # rows of two orientation start masks; bit i represents label i.
        ss=np.zeros((2,self.side),dtype=np.uint32)
        profile=self.profile(tuple(b-a for a,b in rr))
        if profile is None:return ss
        for (a,b),(s,l) in zip(rr,profile):
            for i,k in enumerate(self.labels):
                for o,m in enumerate((s,l)):
                    if (m>>i)&1:
                        for p in self.starts(i,k+o,b-a):ss[o,a+p]|=1<<i
        return ss
    def placements(self, board):
        # H[o,y,x] tests tile's left edge at x on row y.
        # V[o,x,y] tests top edge at y on column x.
        H=np.stack([self.pattern(runs(row)) for row in board],axis=1)
        V=np.stack([self.pattern(runs(col)) for col in board.T],axis=1)
        pair=[]
        for i,k in enumerate(self.labels):
            ps=[]
            for o in (0,1):
                w,h=k+o,k+1-o
                if max(w,h)>self.side:ps.append((w,h,np.empty((0,2),dtype=int)));continue
                a=((H[o]>>i)&1).astype(np.int32);b=((V[1-o]>>i)&1).astype(np.int32)
                ac=np.pad(a,((1,0),(0,0))).cumsum(0);bc=np.pad(b,((1,0),(0,0))).cumsum(0)
                u=(ac[h:]-ac[:-h])[:,:self.side-w+1]==h
                v=((bc[w:]-bc[:-w])[:,:self.side-h+1]==w).T
                ps.append((w,h,np.argwhere(u&v)))
            pair.append(ps)
        return pair
    def check(self,board):
        ps=self.placements(board);side=self.side
        initial=sum(len(c) for p in ps for w,h,c in p);iteration=0
        def integral(a):return np.pad(a.astype(np.int32),((1,0),(1,0))).cumsum(0).cumsum(1)
        def coverage(pair):
            d=np.zeros((side+1,side+1),dtype=np.int32)
            for w,h,c in pair:
                y,x=c.T
                for dy,dx,v in [(0,0,1),(h,0,-1),(0,w,-1),(h,w,1)]:np.add.at(d,(y+dy,x+dx),v)
            return d.cumsum(0).cumsum(1)[:side,:side]
        while True:
            iteration+=1;totals=[sum(len(c) for w,h,c in p) for p in ps];total=sum(totals)
            def out(reason,**details):return dict(excluded=reason,initial_placements=initial,remaining_placements=total,iterations=iteration,**details)
            if min(totals)==0:return out('no position-supported placement',label=self.labels[totals.index(0)])
            covers=[coverage(p) for p in ps];possible=np.stack([c>0 for c in covers]);number=possible.sum(0)
            holes=np.argwhere((board!=0)&(number==0))
            if len(holes):return out('uncoverable cell',cell=holes[0].tolist())
            required=np.stack([(c==t)|((number==1)&p) for c,t,p in zip(covers,totals,possible)]);rc=required.sum(0)
            conflicts=np.argwhere(rc>1)
            if len(conflicts):return out('conflicting mandatory cells',cell=conflicts[0].tolist())
            for i,p in enumerate(ps):
                own=integral(required[i]);foreign=integral((rc!=0)&~required[i]);need=int(required[i].sum());new=[]
                for w,h,c in p:
                    y,x=c.T
                    def rect(a):return a[y+h,x+w]-a[y,x+w]-a[y+h,x]+a[y,x]
                    keep=(rect(own)==need)&(rect(foreign)==0);new.append((w,h,c[keep]))
                ps[i]=new
            if sum(len(c) for p in ps for w,h,c in p)==total:return out(None)

def controls(z):
    # Exhaustively compare the DP with independent enumeration of the five states
    # for each other label (skip, prefix short/long, suffix short/long).
    checks=0
    for labels in [(1,2,4),(2,3,7,9),(1,3,4,6,7)]:
        f=Positional(labels,24)
        for i,k in enumerate(labels):
            others=[j for j in labels if j!=k];exact=set()
            for choices in itertools.product(range(5),repeat=len(others)):
                a=b=0
                for j,c in zip(others,choices):
                    if c in (1,2):a+=j+c-1
                    if c in (3,4):b+=j+c-3
                exact.add((a,b))
            for a in range(25):
                for b in range(25):assert bool(f.dp[i][a]>>b&1)==((a,b) in exact);checks+=1
    positive=tiles(b'\n'.join(z.read('control.log').splitlines()[1:-1]));assert not board_without(16,positive).any()
    import random
    rng=random.Random(20261208);n=0
    for i in range(24):
        remain=rng.sample(positive,1+i%len(positive));ids={t[0] for t in remain};b=board_without(16,[t for t in positive if t[0] not in ids]);f=Positional(ids,16);ps=f.placements(b)
        for k,x,y,w,h in remain:
            p=ps[f.labels.index(k)][w-k];assert p[:2]==(w,h);assert np.any(np.all(p[2]==[y,x],axis=1));n+=1
        assert f.check(b)['excluded'] is None
    return dict(dp_pairs=checks,positive_boards=24,actual_placements_preserved=n)

def main():
    p=pathlib.Path(sys.argv[1]);out=pathlib.Path(sys.argv[2]);data=p.read_bytes();z=zipfile.ZipFile(p);assert z.testzip() is None
    manifest=z.read('SHA256SUMS').decode().splitlines()
    for line in manifest:
        h,name=line.split(maxsplit=1);name=name.lstrip('*').removeprefix('./');assert hashlib.sha256(z.read(name)).hexdigest()==h
    assert gitblob(data)=='0725cd7dffe2932b051220f4bd4375d9ca3f0e6d'
    ctrl=controls(z);print('controls',ctrl,flush=True);seed=tiles(z.read('seed.txt'));doms=z.read('domains.txt').decode().splitlines();filters={};results=[]
    def save():
        report=dict(scope='archived deferred frames, already counted in original exclusions; no new domain coverage',archive_git_blob=gitblob(data),manifest_entries=len(manifest),controls=ctrl,frames=len(results),reasons=dict(collections.Counter(r['excluded'] or 'survives' for r in results)),results=results);out.write_text(json.dumps(report,indent=2)+'\n')
    for name in sorted(z.namelist()):
        if not name.startswith('deferred/'):continue
        frame=tiles(z.read(name));idx=int(name.split('/')[1].split('-')[0]);removed,new1,new2=map(int,doms[idx].split()[5:8]);expected={t[0] for t in seed if t[1]==0 or t[2]==0 or t[1]+t[3]==198 or t[2]+t[4]==198};expected.remove(removed);expected.update([new1,new2]);assert {t[0] for t in frame}==expected
        ids=tuple(sorted({t[0] for t in seed}-expected));board=board_without(198,frame);assert board.sum()==sum(k*(k+1) for k in ids)
        if ids not in filters:filters[ids]=Positional(ids,198)
        r=filters[ids].check(board);results.append(dict(frame=name,remaining=ids,**r));save();print(len(results),name,r,flush=True)
if __name__=='__main__':main()
