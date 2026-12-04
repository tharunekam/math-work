"""Repair a symbolic bridge packing while allowing partially frozen poles."""
from bridge_cp import solve, HERE, full_slots, slots_of, frozen
from diagram_cap import blocked
from fractions import Fraction
from collections import defaultdict,Counter
from pathlib import Path
import json,random,argparse,time

def poles(e):
    a,b=e
    if min(a,b)>=0:return [(a+b,Fraction(2,b-a))]
    u,l,z=(a,-b,1) if b<0 else (b,-a,-1)
    return [(2*(u+l),Fraction(2*z,l)),(2*(u-l),-Fraction(2*z,l))]

def groups(es):
    buckets=defaultdict(set)
    for e in es:
        for pole,_ in poles(e):buckets[pole].add(e)
    unseen=set(es)
    while unseen:
        e=next(iter(unseen));q=[e];g=set()
        while q:
            x=q.pop()
            if x not in unseen:continue
            g.add(x);unseen.remove(x)
            for po,v in poles(x):q.extend(buckets[po]&unseen)
        yield g

def validate_partial(C,es):
    slots=slots_of(es);assert len(slots)==len(set(slots)) and set(slots)<=full_slots(C)
    rs=defaultdict(Fraction)
    for e in es:
        for pole,charge in poles(e):rs[pole]+=charge
    assert not any(rs.values())
    assert len({a for a,b in es if a<0})==sum(a<0 for a,b in es)
    assert len({b for a,b in es if b<0})==sum(b<0 for a,b in es)
    return full_slots(C)-set(slots)

def go(a):
    rng=random.Random(a.seed);pool={};best=1000;t0=time.monotonic();counts=Counter();seen=set()
    def record(es,inputseed=False):
        nonlocal best
        es=frozenset(tuple(e)for e in es)
        if es in pool:return
        missing=validate_partial(a.C,es);score=len(missing);cy=blocked(a.C,set(es),0);pool[es]=(score,len(cy))
        if score<best:
            best=score
            rec={'C':a.C,'missing':sorted(missing),'remaining':score,'edges':sorted(es),'cycles':len(cy),'input':inputseed}
            with open(a.out,'a') as f:print(json.dumps(rec),file=f)
            print(json.dumps({k:v for k,v in rec.items()if k!='edges'}),flush=True)
    for file in a.files:
        for line in Path(file).read_text().splitlines():
            q=json.loads(line)
            if q['C']==a.C:record(q['edges'],True)
    if not pool:raise ValueError('no seed')
    while time.monotonic()-t0<a.time:
        arr=sorted(pool,key=lambda e:pool[e][0]+rng.uniform(0,4)+rng.random()*pool[e][1]*.5)
        es=rng.choice(arr[:max(1,min(8,len(arr)))]);score=pool[es][0]
        miss=list(full_slots(a.C)-set(slots_of(es)));focus=rng.choice(miss)[0]
        components=list(groups(es));mode=rng.randrange(5);remove=set()
        if mode<2:
            rng.shuffle(components);components.sort(key=lambda g:min(abs(q-focus) for e in g for q in e if q>=0)+rng.uniform(0,22))
            for g in components[:rng.choice([1,2,3])]:remove.update(g)
            if len(remove)>32:remove=set(rng.sample(sorted(remove),rng.randint(10,23)))
        if mode>0:
            def dist(e):
                x=[v for v in e if v>=0]
                if mode==2:return min(abs(v-focus)for v in x)+rng.uniform(0,28)
                if mode==3:return min(abs(v-j)for v in x for j,k in miss)+rng.uniform(0,28)
                if mode==4:return abs(sum(x)/len(x)-focus)+rng.uniform(0,28)
                return rng.uniform(0,30)
            remove.update(sorted(es,key=dist)[:rng.choice([3,5,7,9,12,16,22])])
        fixed=es-remove;budget=max(0,score-rng.choice([-1,0,1,1,1,2,3]))
        key=(fixed,budget)
        if key in seen:continue
        seen.add(key)
        r=solve(a.C,a.K,a.per,rng.randrange(100000),None,1,False,True,True,tuple(sorted(fixed)),True,True,budget)
        counts[r['status']]+=1
        if r['status']=='SAT':
            print(r,flush=True);break
        if r['status']=='PARTIAL':record(r['edges'])
    print(json.dumps({'cases':len(seen),'states':len(pool),'results':counts,'best':best,'seconds':round(time.monotonic()-t0,2)}),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('files',nargs='+');p.add_argument('--C',type=int,required=True);p.add_argument('--K',type=int,default=24);p.add_argument('--time',type=float,default=180);p.add_argument('--per',type=float,default=2.5);p.add_argument('--seed',type=int,default=23);p.add_argument('--out',required=True);go(p.parse_args())
