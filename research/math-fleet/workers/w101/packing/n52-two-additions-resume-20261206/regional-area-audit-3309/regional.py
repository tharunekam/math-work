"""Arbitrary rectangular regional area conservation after archived cell-support filtering."""
from baseline import *
from cut_filter import exact_support
from hall_filter import integral
import itertools

def contributions(w,h,c,R):
    y,x=c.T; a,b,d,e=R
    return np.maximum(0,np.minimum(x+w,e)-np.maximum(x,b))*np.maximum(0,np.minimum(y+h,d)-np.maximum(y,a))

def region_filter(ps,b,R):
    a,c,d,e=R; target=int(b[a:d,c:e].sum());vals=[];opts=[]
    for p in ps:
        v=[contributions(w,h,cs,R) for w,h,cs in p];vals.append(v)
        opt=sorted(set().union(*(set(map(int,np.flatnonzero(np.bincount(x)))) for x in v if len(x))))
        if not opt:return None
        opts.append(opt)
    sup=exact_support(opts,target)
    if sup is None:return None
    if all(set(v)==s for v,s in zip(opts,sup)):return ps
    return [[(w,h,cs[np.isin(x,list(s))]) for (w,h,cs),x in zip(p,v)] for p,v,s in zip(ps,vals,sup)]

def regions(b,cells):
    n=len(b);out=set()
    # Interior boxes centered on low-coverage cells, and all four quadrants at two cuts.
    for y,x in cells[:8]:
        for k in (8,16,32):
            out.add((max(0,y-k),max(0,x-k),min(n,y+k+1),min(n,x+k+1)))
    for y,x in [(n//3,n//3),(n//2,n//2),(2*n//3,2*n//3),(n//3,2*n//3),(2*n//3,n//3)]:
        out.update([(0,0,y,x),(y,0,n,x),(0,x,y,n),(y,x,n,n)])
    return sorted(R for R in out if b[R[0]:R[2],R[1]:R[3]].any() and b[R[0]:R[2],R[1]:R[3]].sum()<b.sum())

def apply(ps,b,cells):
    rs=regions(b,cells);before=count(ps)
    for i,R in enumerate(rs):
        ps=region_filter(ps,b,R)
        if ps is None:return None,i+1,R
    return ps,len(rs),None

def controls(z):
    rng=random.Random(202612081140);cases=0;comps=0;support_cases=0
    for _ in range(500):
        w,h,x,y=[rng.randrange(1,9) for _ in range(4)];a,d=sorted(rng.sample(range(18),2));b,e=sorted(rng.sample(range(18),2));R=(a,b,d,e)
        expected=sum(a<=Y<d and b<=X<e for Y in range(y,y+h) for X in range(x,x+w));assert contributions(w,h,np.array([[y,x]]),R).tolist()==[expected];cases+=1
        v=[sorted(set(rng.randrange(15) for _ in range(rng.randrange(1,5)))) for _ in range(rng.randrange(1,6))];t=rng.randrange(50);tuples=[q for q in itertools.product(*v) if sum(q)==t];assert exact_support(v,t)==([set(q[i] for q in tuples) for i in range(len(v))] if tuples else None);support_cases+=1
    pos=tiles(b'\n'.join(z.read('control.log').splitlines()[1:-1]));preserved=0
    for i in range(24):
        rem=rng.sample(pos,1+i%len(pos));ids={t[0] for t in rem};b=board_without(16,[t for t in pos if t[0] not in ids]);f=Positional(ids,16);r,ps=propagate(f,b,True);assert not r['excluded'];ps,_,cells=experiment(ps,b);ps,_,err=apply(ps,b,cells);assert ps is not None,err
        for k,x,y,w,h in rem:
            p=ps[f.labels.index(k)][w-k];assert p[:2]==(w,h) and np.any(np.all(p[2]==[y,x],axis=1));preserved+=1
    return dict(arithmetic_cases=cases,exact_sum_cases=support_cases,positive_boards=24,preserved=preserved)

def main():
    p=pathlib.Path('../n52-3278/w101-n52-isolated-3278-3309.zip');z=zipfile.ZipFile(p);assert z.testzip() is None;data=p.read_bytes();assert gitblob(data)=='0725cd7dffe2932b051220f4bd4375d9ca3f0e6d';manifest=z.read('SHA256SUMS').decode().splitlines()
    for line in manifest:
        h,n=line.split(maxsplit=1);assert hashlib.sha256(z.read(n.lstrip('*').removeprefix('./'))).hexdigest()==h
    ctrl=controls(z);print(ctrl,flush=True);seed=tiles(z.read('seed.txt'));doms=z.read('domains.txt').decode().splitlines();filters={};rows=[];base={r['frame']:r for r in json.loads(pathlib.Path('previous-result.json').read_text())['rows']}
    names=sorted(n for n in z.namelist() if n.startswith('deferred/'))
    if pathlib.Path('regional-result.json').exists():
        old=json.loads(pathlib.Path('regional-result.json').read_text());assert old['controls']==ctrl and old['archive_git_blob']==gitblob(data);rows=old['rows'];assert [r[0] for r in rows]==names[:len(rows)]
    for name in names[len(rows):]:
        frame=tiles(z.read(name));idx=int(name.split('/')[1].split('-')[0]);removed,new1,new2=map(int,doms[idx].split()[5:8]);expected={t[0] for t in seed if t[1]==0 or t[2]==0 or t[1]+t[3]==198 or t[2]+t[4]==198};expected.remove(removed);expected.update([new1,new2]);assert {t[0] for t in frame}==expected
        ids=tuple(sorted({t[0] for t in seed}-expected));b=board_without(198,frame);assert b.sum()==sum(k*(k+1) for k in ids)
        if ids not in filters:filters[ids]=Positional(ids,198)
        r,ps=propagate(filters[ids],b,True);assert not r['excluded'];q,_,cells=experiment(ps,b);before=count(q);assert before==base[name]['remaining'] and [list(c) for c in cells]==base[name]['cells'];q,checks,err=apply(q,b,cells);rows.append([name,before,count(q) if q is not None else 0,checks,err]);pathlib.Path('regional-result.json').write_text(json.dumps(dict(scope='previously exhausted archived frames only',archive_git_blob=gitblob(data),manifest_entries=len(manifest),controls=ctrl,rows=rows),separators=(',',':'))+'\n');print(len(rows),rows[-1],flush=True)
if __name__=='__main__':main()
