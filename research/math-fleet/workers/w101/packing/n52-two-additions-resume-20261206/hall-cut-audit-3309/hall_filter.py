"""Exact cell-capacity Hall relaxation of position-supported oblong placements.
All masks are finite integer sets; no optimization tolerance is used.
Uses the prior scanline necessary condition, reconstructed independently from
W101 d6f23779's positional DP, and adds tight Hall set propagation.
Only previously exhausted boundary frames are tested here.
"""
import collections, functools, hashlib, itertools, json, pathlib, sys, zipfile
import numpy as np
from section_support_v1 import Filter, board_without, tiles, runs, gitblob

class Positional(Filter):
    def __init__(self, labels, side):
        super().__init__(labels); self.side=side; self.dp=[]
        lim=(1<<(side+1))-1
        for k in self.labels:
            d=[0]*(side+1);d[0]=1
            for j in self.labels:
                if j==k:continue
                e=d.copy()
                for p,s in enumerate(d):
                    if not s:continue
                    e[p]|=((s<<j)|(s<<(j+1)))&lim
                    if p+j<=side:e[p+j]|=s
                    if p+j+1<=side:e[p+j+1]|=s
                d=e
            self.dp.append(d)
    @functools.lru_cache(None)
    def starts(self,i,w,length):
        return tuple(p for p in range(max(0,length-w+1)) if self.dp[i][p]>>(length-w-p)&1)
    @functools.lru_cache(None)
    def pattern(self,rr):
        ss=np.zeros((2,self.side),dtype=np.uint32)
        profile=self.profile(tuple(b-a for a,b in rr))
        if profile is None:return ss
        for (a,b),(s,l) in zip(rr,profile):
            for i,k in enumerate(self.labels):
                for o,m in enumerate((s,l)):
                    if (m>>i)&1:
                        for p in self.starts(i,k+o,b-a):ss[o,a+p]|=1<<i
        return ss
    def placements(self,board):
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

def hall(areas, masks):
    """Return worst deficit, all tight masks, per-label intersection, number of tested subsets.
    Slack(T)=capacity(T)-#cells whose allowed labels are all in T.
    If slack<0 no tiling. If zero, every cell outside that confined set must use a label outside T.
    """
    n=len(areas);m=1<<n; full=m-1
    h=np.bincount(np.asarray(masks,dtype=np.int64),minlength=m).astype(np.int64)
    cap=np.zeros(m,dtype=np.int64)
    for i,a in enumerate(areas):
        k=1<<i
        cap[k:2*k]=cap[:k]+a
        h.reshape(-1,2*k)[:,k:]+=h.reshape(-1,2*k)[:,:k]
    slack=cap-h
    bad=int(np.argmin(slack));tight=np.flatnonzero(slack==0)
    # In particular full is tight when the total residual area matches.
    assert cap[-1]==len(masks)
    intersections=[]
    for i in range(n):
        v=tight[(tight&(1<<i))!=0]
        intersections.append(int(np.bitwise_and.reduce(v,initial=full)))
    return int(slack[bad]),bad,intersections,len(tight),m

def count(ps):return sum(len(c) for p in ps for w,h,c in p)
def integral(a):return np.pad(a.astype(np.int32),((1,0),(1,0))).cumsum(0).cumsum(1)
def coverage(pair,side):
    d=np.zeros((side+1,side+1),dtype=np.int32)
    for w,h,c in pair:
        y,x=c.T
        for dy,dx,v in [(0,0,1),(h,0,-1),(0,w,-1),(h,w,1)]:np.add.at(d,(y+dy,x+dx),v)
    return d.cumsum(0).cumsum(1)[:side,:side]

def propagate(f,board,with_hall):
    ps=f.placements(board);side=f.side; areas=[k*(k+1) for k in f.labels]
    initial=count(ps); subsets=0; it=0; removed_hall=0; tight_counts=[]
    while True:
        it+=1;totals=[sum(len(c) for w,h,c in p) for p in ps];total=sum(totals)
        def out(reason,**details):return dict(excluded=reason,initial=initial,remaining=total,iterations=it,hall_removed=removed_hall,subsets_tested=subsets,tight_counts=tight_counts,**details),ps
        if min(totals)==0:return out('no placement')
        covers=[coverage(p,side) for p in ps];possible=np.stack([c>0 for c in covers]);number=possible.sum(0)
        if np.any((board!=0)&(number==0)):return out('uncoverable cell')
        required=np.stack([(c==t)|((number==1)&p) for c,t,p in zip(covers,totals,possible)]);rc=required.sum(0)
        if np.any(rc>1):return out('conflicting mandatory cells')
        masks=np.zeros(board.shape,dtype=np.uint32)
        for i,p in enumerate(possible):masks|=p.astype(np.uint32)<<i
        if with_hall:
            deficit,bad,intersections,tight,checks=hall(areas,masks[board!=0]);subsets+=checks;tight_counts.append(tight)
            if deficit<0:return out('Hall deficit',slack=deficit,label_set=[k for i,k in enumerate(f.labels) if bad>>i&1])
        for i,p in enumerate(ps):
            own=integral(required[i]);foreign=integral((rc!=0)&~required[i]);need=int(required[i].sum());new=[]
            if with_hall: forb=integral((masks & np.uint32(((1<<len(areas))-1)^intersections[i]))!=0)
            for w,h,c in p:
                y,x=c.T
                def rect(a):return a[y+h,x+w]-a[y,x+w]-a[y+h,x]+a[y,x]
                keep=(rect(own)==need)&(rect(foreign)==0)
                if with_hall:
                    extra=(rect(forb)==0);removed_hall+=int(np.count_nonzero(keep&~extra));keep&=extra
                new.append((w,h,c[keep]))
            ps[i]=new
        if count(ps)==total:return out(None)

def controls(z):
    # Compare subset-transform and tight restrictions against exhaustive assignment.
    import random
    rng=random.Random(20261208);checked=0;impossible=0;feasible=0;tight_edges=0
    for case in range(400):
        n=rng.randint(2,4);N=rng.randint(n,8);cuts=sorted(rng.sample(range(1,N),n-1));area=np.diff([0]+cuts+[N]).tolist()
        masks=[rng.randrange(1,1<<n) for _ in range(N)]
        d,b,ints,t,c=hall(area,masks)
        brute=[sum(area[i] for i in range(n) if s>>i&1)-sum(m&~s==0 for m in masks) for s in range(1<<n)]
        assert d==min(brute) and brute[b]==d
        solutions=[]
        for a in itertools.product(*[[i for i in range(n) if m>>i&1] for m in masks]):
            if [a.count(i) for i in range(n)]==area:solutions.append(a)
        assert (d>=0)==bool(solutions)
        if not solutions:impossible+=1
        else:
            feasible+=1
            for a in solutions:
                for m,i in zip(masks,a):assert m&~ints[i]==0;tight_edges+=1
        checked+=c
    positive=tiles(b'\n'.join(z.read('control.log').splitlines()[1:-1]));assert not board_without(16,positive).any()
    pos=0
    for i in range(24):
        remain=rng.sample(positive,1+i%len(positive));ids={t[0] for t in remain};b=board_without(16,[t for t in positive if t[0] not in ids]);f=Positional(ids,16);r,ps=propagate(f,b,True);assert not r['excluded']
        for k,x,y,w,h in remain:
            p=ps[f.labels.index(k)][w-k];assert p[:2]==(w,h) and np.any(np.all(p[2]==[y,x],axis=1));pos+=1
    return dict(random_assignment_cases=400,feasible=feasible,infeasible=impossible,subset_comparisons=checked,solution_edges_verified=tight_edges,positive_boards=24,actual_placements_preserved=pos)

def main():
    p=pathlib.Path(sys.argv[1]);out=pathlib.Path(sys.argv[2]);data=p.read_bytes();z=zipfile.ZipFile(p);assert z.testzip() is None
    manifest=z.read('SHA256SUMS').decode().splitlines()
    for line in manifest:
        h,name=line.split(maxsplit=1);name=name.lstrip('*').removeprefix('./');assert hashlib.sha256(z.read(name)).hexdigest()==h
    assert gitblob(data)=='0725cd7dffe2932b051220f4bd4375d9ca3f0e6d'
    ctrl=controls(z);print('controls',ctrl,flush=True);seed=tiles(z.read('seed.txt'));doms=z.read('domains.txt').decode().splitlines();filters={};results=[]
    def save():
        report=dict(scope='archived deferred frames only; no additional domain exclusions',archive_git_blob=gitblob(data),archive_sha256=hashlib.sha256(data).hexdigest(),manifest_entries=len(manifest),controls=ctrl,frames=len(results),baseline_remaining=sum(r['baseline']['remaining'] for r in results),hall_remaining=sum(r['hall']['remaining'] for r in results),hall_subsets_tested=sum(r['hall']['subsets_tested'] for r in results),newly_excluded=sum(r['hall']['excluded'] is not None and r['baseline']['excluded'] is None for r in results),results=results);out.write_text(json.dumps(report,indent=2)+'\n')
    for name in sorted(z.namelist()):
        if not name.startswith('deferred/'):continue
        frame=tiles(z.read(name));idx=int(name.split('/')[1].split('-')[0]);removed,new1,new2=map(int,doms[idx].split()[5:8]);expected={t[0] for t in seed if t[1]==0 or t[2]==0 or t[1]+t[3]==198 or t[2]+t[4]==198};expected.remove(removed);expected.update([new1,new2]);assert {t[0] for t in frame}==expected
        ids=tuple(sorted({t[0] for t in seed}-expected));board=board_without(198,frame);assert board.sum()==sum(k*(k+1) for k in ids)
        if ids not in filters:filters[ids]=Positional(ids,198)
        f=filters[ids];base,_=propagate(f,board,False);r,_=propagate(f,board,True);assert r['remaining']<=base['remaining'] or r['excluded']
        results.append(dict(frame=name,remaining_labels=ids,baseline=base,hall=r));save();print(len(results),name,base['remaining'],r['remaining'],r['excluded'],r['tight_counts'],flush=True)
if __name__=='__main__':main()
