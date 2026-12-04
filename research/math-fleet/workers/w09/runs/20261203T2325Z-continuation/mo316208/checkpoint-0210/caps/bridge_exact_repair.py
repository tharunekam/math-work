"""Release marked arcs from near-complete caps and solve with unrestricted low labels."""
from bridge_all_labels import run,validate_partial
from pathlib import Path
from itertools import combinations
from collections import Counter
import argparse, json, time, random, hashlib
def main(a):
    rng=random.Random(a.seed);st=time.monotonic();pool=[];ct=Counter();maxd=0;found=False
    for f in a.files:
        for l in Path(f).read_text().splitlines():
            q=json.loads(l)
            if q['remaining']<=a.holes and (not a.require_acyclic or not q['cycles']):
                es=frozenset(map(tuple,q['edges']));assert len(validate_partial(q['C'],es))==q['remaining']
                if (q['C'],es)not in pool:pool.append((q['C'],es))
    trials=[]
    for C,es in pool:
        absent=list(validate_partial(C,es))
        for k in a.release:
            for rs in combinations(es,k):
                newslots=sum((x>=0)+(y>=0)for x,y in rs);m=len(absent)+newslots
                if m>a.maxholes:continue
                near=sum(min(abs(u-v)for v in e if v>=0 for u,t in absent)for e in rs)
                priority=2*m+near*.15+rng.uniform(0,6)
                trials.append((priority,C,es,rs))
    trials.sort(key=lambda z:z[0])
    for _,C,es,rs in trials:
        if time.monotonic()-st>a.time:break
        r=run(C,es-set(rs),a.per);ct[r['status']]+=1;maxd=max(maxd,r['divisor_poles'])
        key=hashlib.sha256(repr(sorted(es)).encode()).hexdigest()
        rec={**r,'source_hash':key,'released':rs}
        with open(a.out,'a') as f:print(json.dumps(rec),file=f)
        if r['witness']:
            print(json.dumps(rec),flush=True);found=True;break
    print(json.dumps({'base_states':len(pool),'trial_space':len(trials),'results':ct,'candidate':found,'max_divisor_poles':maxd,'seconds':round(time.monotonic()-st,2)}),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('files',nargs='+');p.add_argument('--release',type=int,nargs='+',default=[0,1]);p.add_argument('--holes',type=int,default=10);p.add_argument('--maxholes',type=int,default=13);p.add_argument('--seed',type=int,default=31);p.add_argument('--time',type=float,default=160);p.add_argument('--per',type=float,default=8);p.add_argument('--require-acyclic',action='store_true');p.add_argument('--out',required=True);main(p.parse_args())
