from bridge_all_labels import run,validate_partial
from bridge_local_cp import poles
from diagram_cap import blocked
from pathlib import Path
from collections import Counter
import argparse,json,time,random

def main(a):
    rng=random.Random(a.seed);start=time.monotonic();pool={};best=999;seen=set();counts=Counter();outpath=Path(a.out)
    def store(C,es,inp=False):
        nonlocal best
        es=frozenset(tuple(e)for e in es);missing=validate_partial(C,es);state=(C,es)
        if state in pool:return
        cycles=blocked(C,set(es),0);pool[state]=(missing,cycles)
        if len(missing)<best or len(missing)==best and not inp:
            best=len(missing);rec=dict(C=C,remaining=best,missing=sorted(missing),cycles=len(cycles),edges=sorted(es))
            with outpath.open('a')as f:print(json.dumps(rec),file=f)
            print(json.dumps({k:v for k,v in rec.items()if k!='edges'}),flush=True)
    for f in a.files:
        for line in Path(f).read_text().splitlines():
            q=json.loads(line)
            if q['remaining']<=a.initial:store(q['C'],q['edges'],True)
    while time.monotonic()-start<a.seconds:
        rs=sorted(pool,key=lambda s:len(pool[s][0])+rng.uniform(0,2.4)+len(pool[s][1])*.2)
        C,es=rng.choice(rs[:rng.randint(1,min(12,len(rs)))]);absent,cycles=pool[C,es];vs=[u for u,k in absent];center=rng.choice(vs)
        rem=set()
        if cycles and rng.random()<.8:rem.update(rng.choice(cy) for cy in cycles)
        mode=rng.randrange(5);n=rng.choice([2,3,3,4,4,5,6,7,8]);noise=rng.uniform(1,16)
        freq=Counter(v for e in es for z,w in poles(e)for v in [z])
        def dist(e):
            up=[v for v in e if v>=0];mids=[z/2 for z,_ in poles(e)]
            if mode==0:return rng.random()
            if mode==1:d=min(abs(u-center)for u in up)
            if mode==2:d=min(abs(u-x)for u in up for x in vs)
            if mode==3:d=min(abs(u-center)for u in mids)
            if mode==4:d=min(abs(u-x)for u in mids for x in vs)
            return d+rng.uniform(0,noise)
        rem.update(sorted(es,key=dist)[:n]);fixed=es-rem;m=len(absent)+sum((a>=0)+(b>=0)for a,b in rem)
        # Most small neighborhoods get the mathematically complete label domain.
        label=None if m<=14 else a.K
        if m>25:continue
        budget=max(2,len(absent)-rng.choice([-2,-1,0,0,1,1,2,3,4]));key=(C,fixed,budget,label)
        if key in seen:continue
        seen.add(key);r=run(C,fixed,3,budget,label,rem);counts[r['status']]+=1
        if r['status']=='PARTIAL':store(C,r['edges'])
        if r['status']=='SAT':
            outpath.with_suffix('.witness.json').write_text(json.dumps(r['witness'],indent=2)+'\n');print('CERTIFICATE',flush=True);break
    print(json.dumps({'cases':len(seen),'states':len(pool),'results':counts,'best':best,'seconds':round(time.monotonic()-start,2)}),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('files',nargs='+');p.add_argument('--seconds',type=float,default=180);p.add_argument('--K',type=int,default=32);p.add_argument('--seed',type=int,default=928);p.add_argument('--initial',type=int,default=10);p.add_argument('--out',required=True);main(p.parse_args())
