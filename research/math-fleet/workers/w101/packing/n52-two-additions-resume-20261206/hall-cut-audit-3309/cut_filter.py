"""Exact one-cut area-support filter. All arithmetic is integer.
For a fixed cut, prefix bitsets encode reachable area and suffix bitsets encode
remaining deficits. Intersect them to test every contribution for every tile.
Independent exhaustive controls precede the physical experiment.
"""
import collections, hashlib, itertools, json, pathlib, random, sys, zipfile
import numpy as np
from hall_filter import Positional, propagate, count
from section_support_v1 import board_without, tiles, gitblob

def exact_support(values,target):
    mins=[min(v) for v in values]; target-=sum(mins)
    if target<0 or target>sum(max(v)-a for v,a in zip(values,mins)):return None
    opts=[[int(x)-a for x in v if int(x)-a<=target] for v,a in zip(values,mins)]
    lim=(1<<(target+1))-1; pre=[1]
    for v in opts:
        a=0
        for d in v:a|=pre[-1]<<d
        pre.append(a&lim)
    if not (pre[-1]>>target)&1:return None
    suf=[0]*(len(values)+1);suf[-1]=1<<target
    for i in reversed(range(len(values))):
        for d in opts[i]:suf[i]|=suf[i+1]>>d
    return [set(d+mins[i] for d in v if pre[i]&(suf[i+1]>>d)) for i,v in enumerate(opts)]

def sweep(ps,board,axis):
    side=board.shape[0]; lengths=board.sum(axis=0 if axis==1 else 1);targets=np.cumsum(lengths)
    coords=[]
    for p in ps:
        coords.append([(w if axis==1 else h,h if axis==1 else w,np.unique(c[:,axis])) for w,h,c in p])
    allowed=[[np.ones(side,dtype=bool) for _ in p] for p in ps]; checks=0;unsup=0
    # Each contribution is derived from actual remaining candidate starts.
    # All cuts use the same conservative snapshot, then intersect their supports.
    for t in range(1,side):
        ar=[];sets=[]
        for p in coords:
            vals=[perp*np.clip(t-xs,0,w) for w,perp,xs in p];ar.append(vals)
            sets.append(sorted(set().union(*(set(map(int,v)) for v in vals))))
        target=int(targets[t-1]); sup=exact_support(sets,target);checks+=1
        if sup is None:return None,dict(cut=t,axis=axis,target=target,checks=checks)
        for i,(v,s) in enumerate(zip(ar,sup)):
            unsup+=len(sets[i])-len(s)
            for o,a in enumerate(v):
                xs=coords[i][o][2];ok=np.isin(a,list(s));allowed[i][o][xs[~ok]]=False
    result=[]
    for i,p in enumerate(ps):
        result.append([(w,h,c[allowed[i][o][c[:,axis]]]) for o,(w,h,c) in enumerate(p)])
    return result,dict(axis=axis,checks=checks,unsupported_contributions=unsup)

def filtercuts(f,board):
    base,ps=propagate(f,board,True);initial=count(ps); stats=[]
    if base['excluded']:return base,ps
    for it in range(1,5):
        old=count(ps)
        for axis in (0,1):
            ps,r=sweep(ps,board,axis);stats.append(r)
            if ps is None:return dict(excluded='cut area contradiction',initial=initial,remaining=0,stats=stats),ps
            if not all(any(len(c) for _,_,c in p) for p in ps):return dict(excluded='no cut-supported placement',initial=initial,remaining=count(ps),stats=stats),ps
        if count(ps)==old:break
    return dict(excluded=None,initial=initial,remaining=count(ps),iterations=it,stats=stats),ps

def controls(z):
    rng=random.Random(20261208);cases=0;supports=0
    for _ in range(500):
        n=rng.randrange(1,6);v=[sorted(set(rng.randrange(0,15) for _ in range(rng.randrange(1,5)))) for i in range(n)];t=rng.randrange(0,50)
        tuples=[q for q in itertools.product(*v) if sum(q)==t];expected=[{q[i] for q in tuples} for i in range(n)] if tuples else None
        assert exact_support(v,t)==expected;cases+=1;supports+=sum(len(s) for s in expected or [])
    positive=tiles(b'\n'.join(z.read('control.log').splitlines()[1:-1]));assert not board_without(16,positive).any();n=0
    for i in range(24):
        remain=rng.sample(positive,1+i%len(positive));ids={t[0] for t in remain};board=board_without(16,[t for t in positive if t[0] not in ids]);f=Positional(ids,16);r,ps=filtercuts(f,board);assert not r['excluded'],r
        for k,x,y,w,h in remain:
            p=ps[f.labels.index(k)][w-k];assert p[:2]==(w,h) and np.any(np.all(p[2]==[y,x],axis=1));n+=1
    return dict(exhaustive_cases=cases,supported_values=supports,positive_boards=24,actual_placements_preserved=n)

def main():
    p=pathlib.Path(sys.argv[1]);out=pathlib.Path(sys.argv[2]);data=p.read_bytes();z=zipfile.ZipFile(p);assert z.testzip() is None
    manifest=z.read('SHA256SUMS').decode().splitlines()
    for line in manifest:
        h,name=line.split(maxsplit=1);name=name.lstrip('*').removeprefix('./');assert hashlib.sha256(z.read(name)).hexdigest()==h
    assert gitblob(data)=='0725cd7dffe2932b051220f4bd4375d9ca3f0e6d'
    ctrl=controls(z);print('controls',ctrl,flush=True);seed=tiles(z.read('seed.txt'));doms=z.read('domains.txt').decode().splitlines();filters={};results=[]
    if out.exists():
        old=json.loads(out.read_text());assert old['archive_git_blob']==gitblob(data) and old['controls']==ctrl
        results=old['results'];expected=sorted(n for n in z.namelist() if n.startswith('deferred/'));assert [r['frame'] for r in results]==expected[:len(results)]
    done={r['frame'] for r in results}
    def save():
        report=dict(scope='archived deferred frames only; no additional domain exclusions',archive_git_blob=gitblob(data),archive_sha256=hashlib.sha256(data).hexdigest(),manifest_entries=len(manifest),controls=ctrl,frames=len(results),initial=sum(r['initial'] for r in results),remaining=sum(r['remaining'] for r in results),cuts=sum(s['checks'] for r in results for s in r['stats']),excluded=sum(r['excluded'] is not None for r in results),results=results);out.write_text(json.dumps(report,indent=2)+'\n')
    for name in sorted(z.namelist()):
        if not name.startswith('deferred/') or name in done:continue
        frame=tiles(z.read(name));idx=int(name.split('/')[1].split('-')[0]);removed,new1,new2=map(int,doms[idx].split()[5:8]);expected={t[0] for t in seed if t[1]==0 or t[2]==0 or t[1]+t[3]==198 or t[2]+t[4]==198};expected.remove(removed);expected.update([new1,new2]);assert {t[0] for t in frame}==expected
        ids=tuple(sorted({t[0] for t in seed}-expected));board=board_without(198,frame);assert board.sum()==sum(k*(k+1) for k in ids)
        if ids not in filters:filters[ids]=Positional(ids,198)
        r,_=filtercuts(filters[ids],board);results.append(dict(frame=name,remaining_labels=ids,**r));save();print(len(results),name,r['initial'],r['remaining'],r['excluded'],flush=True)
if __name__=='__main__':main()
