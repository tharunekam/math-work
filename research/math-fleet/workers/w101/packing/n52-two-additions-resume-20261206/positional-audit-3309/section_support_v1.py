"""Necessary tiling filter: disjoint inventories on each line + orientation support.
No full packing search or new reserved domains. Requires numpy.
"""
import argparse, base64, collections, functools, hashlib, json, pathlib, zipfile
import numpy as np

def gitblob(b): return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def tiles(s): return [tuple(map(int,l.split())) for l in s.decode().splitlines() if l.strip()]
def runs(row):
    d=np.diff(np.r_[0,row,0]); return tuple(zip(np.flatnonzero(d==1).tolist(),np.flatnonzero(d==-1).tolist()))
class Filter:
    def __init__(self, labels):
        self.labels=tuple(sorted(labels)); self.full=(1<<len(labels))-1
        self.sums=[0]*(self.full+1); self.counts=[0]*(self.full+1)
        self.bylen=collections.defaultdict(list)
        for m in range(1,self.full+1):
            p=m&(m-1); i=(m^p).bit_length()-1
            s=self.sums[m]=self.sums[p]+self.labels[i]; c=self.counts[m]=self.counts[p]+1
            for l in range(s,s+c+1): self.bylen[l].append(m)
    @functools.lru_cache(None)
    def profile(self, lengths):
        # Each run chooses a nonempty mask; masks must be pairwise disjoint.
        # For fixed mask m, excess length over sum(n) is the number of long sides.
        if not lengths:return ()
        choices=[self.bylen[l] for l in lengths]
        @functools.lru_cache(None)
        def feasible(j,avail):
            if j==len(lengths): return True
            return any(m&avail==m and feasible(j+1,avail^m) for m in choices[j])
        if not feasible(0,self.full): return None
        result=[]
        for j,l in enumerate(lengths):
            others=tuple(choices[k] for k in range(len(lengths)) if k!=j)
            @functools.lru_cache(None)
            def rest(k,avail):
                if k==len(others):return True
                return any(m&avail==m and rest(k+1,avail^m) for m in others[k])
            short=long=0
            for m in choices[j]:
                if not rest(0,self.full^m):continue
                delta=l-self.sums[m]; c=self.counts[m]
                if delta<c:short|=m
                if delta>0:long|=m
            result.append((short,long))
        return tuple(result)
    def support(self, board):
        n=len(self.labels); side=board.shape[0]; dtype=np.uint32
        # At each cell use bit masks of labels that could cover it with short/long horizontal side.
        axes=[]
        for a in (board,board.T):
            short=np.zeros((side,side),dtype=dtype); long=short.copy()
            for j,row in enumerate(a):
                rr=runs(row); p=self.profile(tuple(b-a for a,b in rr))
                if p is None:return {'excluded':'disjoint line masks','axis':len(axes),'line':j,'runs':rr}
                for (a,b),(s,l) in zip(rr,p):short[j,a:b]=s;long[j,a:b]=l
            axes.append((short,long))
        hs,hl=axes[0];vs,vl=(x.T for x in axes[1]); placement_counts=[]; placements=[]
        for i,k in enumerate(self.labels):
            bit=1<<i; counts=[]; pair=[]
            for w,h,A,B in [(k,k+1,hs,vl),(k+1,k,hl,vs)]:
                mask=((A&bit)!=0)&((B&bit)!=0)
                if w>side or h>side: counts.append(0); pair.append((w,h,np.empty((0,2),dtype=int))); continue
                p=np.pad(mask.astype(np.int32),((1,0),(1,0))).cumsum(0).cumsum(1)
                win=p[h:,w:]-p[:-h,w:]-p[h:,:-w]+p[:-h,:-w]
                coords=np.argwhere(win==w*h); counts.append(len(coords)); pair.append((w,h,coords))
            if sum(counts)==0:return {'excluded':'no orientation-supported rectangle','label':k,'counts':counts}
            placement_counts.append([k,*counts]);placements.append(pair)
        # Enforce coverage and mandatory-cell constraints to a fixed point.
        initial=sum(sum(x[1:]) for x in placement_counts)
        def integral(a):return np.pad(a.astype(np.int32),((1,0),(1,0))).cumsum(0).cumsum(1)
        def coverage(pair):
            d=np.zeros((side+1,side+1),dtype=np.int32)
            for w,h,coords in pair:
                y,x=coords.T
                for dy,dx,v in [(0,0,1),(h,0,-1),(0,w,-1),(h,w,1)]: np.add.at(d,(y+dy,x+dx),v)
            return d.cumsum(0).cumsum(1)[:side,:side]
        iterations=0
        while True:
            iterations+=1
            covers=[coverage(p) for p in placements]; totals=[sum(len(c) for w,h,c in p) for p in placements]
            possible=np.stack([c>0 for c in covers]); number=possible.sum(0)
            holes=np.argwhere((board!=0)&(number==0))
            if len(holes):return {'excluded':'uncoverable cell','cell_yx':holes[0].tolist(),'iterations':iterations,'initial_placements':initial,'remaining_placements':sum(totals)}
            required=np.stack([(c==t)|((number==1)&poss) for c,t,poss in zip(covers,totals,possible)])
            rc=required.sum(0)
            conflicts=np.argwhere(rc>1)
            if len(conflicts):return {'excluded':'conflicting mandatory cells','cell_yx':conflicts[0].tolist(),'iterations':iterations,'initial_placements':initial,'remaining_placements':sum(totals)}
            for i,p in enumerate(placements):
                own=integral(required[i]); foreign=integral((rc!=0)&~required[i]); need=int(required[i].sum()); new=[]
                for w,h,c in p:
                    y,x=c.T
                    def rect(a):return a[y+h,x+w]-a[y,x+w]-a[y+h,x]+a[y,x]
                    keep=(rect(own)==need)&(rect(foreign)==0);new.append((w,h,c[keep]))
                if not any(len(c) for _,_,c in new):return {'excluded':'mandatory cells remove all placements','label':self.labels[i],'iterations':iterations,'initial_placements':initial,'remaining_placements':sum(totals)}
                placements[i]=new
            final=sum(len(c) for p in placements for w,h,c in p)
            if final==sum(totals):break
        return {'excluded':None,'placement_counts':placement_counts,'iterations':iterations,'initial_placements':initial,'remaining_placements':final}

def board_without(side, fixed):
    b=np.ones((side,side),dtype=np.int8)
    for k,x,y,w,h in fixed:
        assert sorted((w,h))==[k,k+1] and 0<=x<=side-w and 0<=y<=side-h
        assert b[y:y+h,x:x+w].all(); b[y:y+h,x:x+w]=0
    return b

def main():
    ap=argparse.ArgumentParser();ap.add_argument('archive');ap.add_argument('out'); args=ap.parse_args()
    p=pathlib.Path(args.archive); data=p.read_bytes(); z=zipfile.ZipFile(p)
    assert z.testzip() is None
    manifest=z.read('SHA256SUMS').decode().splitlines()
    for line in manifest:
        h,name=line.split(maxsplit=1); name=name.lstrip('*').removeprefix('./'); assert hashlib.sha256(z.read(name)).hexdigest()==h,name
    seed=tiles(z.read('seed.txt')); assert len(seed)==len({t[0] for t in seed})==32
    positive=tiles(b"\n".join(z.read("control.log").splitlines()[1:-1])); assert not board_without(16,positive).any()
    # Positive controls: retain up to seven tiles, including arbitrary orientations; their true placement must survive.
    import random
    rng=random.Random(20261208); controls=[]
    for i in range(12):
        remain=rng.sample(positive,1+i%7); ids={t[0] for t in remain}; b=board_without(16,[t for t in positive if t[0] not in ids]); f=Filter(ids); r=f.support(b);assert not r['excluded'],r;controls.append(sorted(ids))
    doms=z.read('domains.txt').decode().splitlines(); results=[]; filters={}
    for n in sorted(z.namelist()):
        if not n.startswith('deferred/'):continue
        idx=int(n.split('/')[1].split('-')[0]); cs=list(map(int,doms[idx].split())); removed,new1,new2=cs[5:8]
        frame=tiles(z.read(n)); assert len(frame)==len({t[0] for t in frame})==15
        expected={t[0] for t in seed if t[1]==0 or t[2]==0 or t[1]+t[3]==198 or t[2]+t[4]==198};expected.remove(removed);expected.update([new1,new2]);assert {t[0] for t in frame}==expected
        ids=tuple(sorted({t[0] for t in seed}-expected)); b=board_without(198,frame);assert int(b.sum())==sum(k*(k+1) for k in ids)
        if ids not in filters:filters[ids]=Filter(ids)
        results.append({'frame':n,'remaining':ids,**filters[ids].support(b)})
    report={'scope':'archived deferred frames only; no new domain exclusions claimed','archive_git_blob':gitblob(data),'archive_sha256':hashlib.sha256(data).hexdigest(),'manifest_entries':len(manifest),'positive_controls':controls,'frames':len(results),'new_filter_excluded':sum(bool(r['excluded']) for r in results),'reasons':dict(collections.Counter(r['excluded'] or 'survives' for r in results)),'results':results}
    pathlib.Path(args.out).write_text(json.dumps(report,indent=2)+'\n');print({k:v for k,v in report.items() if k not in ['results','positive_controls']})
if __name__=='__main__':main()
