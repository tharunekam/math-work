"""Search a Q upper cap with the cost of one authentic removable interior edge."""
from __future__ import annotations
import argparse, json, math, random, time
from collections import defaultdict,Counter
from fractions import Fraction
from pathlib import Path
import q7_long_search as q
from q7_moment_cuts import enforce

def input_rows(file):
    path=Path(file);text=path.read_text()
    if path.suffix=='.json':
        value=json.loads(text)
        return value if isinstance(value,list) else [value]
    return [json.loads(line)for line in text.splitlines() if line.strip()]

def check(C,edges,complete):
    es=set(edges);p=q.PACKET;s=sorted(q.slots_of(es));raw=p.slots(C);assert len(s)==len(set(s)) and set(s)<=raw
    assert all(max(e)>=0 and e[0]!=e[1] and e[::-1]not in es for e in es)
    assert len({a for a,b in es if a<0})==sum(a<0 for a,b in es) and len({b for a,b in es if b<0})==sum(b<0 for a,b in es)
    balances=defaultdict(Fraction)
    for e in es:
        for z,w in q.poles(e):balances[z]+=w
    bad=[(k,w)for k,w in balances.items()if w];assert len(bad)==1
    z,charge=bad[0];assert z%2==0;s=z//2;g=-Fraction(4,charge);assert g.denominator==1;g=int(g)
    matching=[(a,b)for a,b in p.edges if b-a==g];assert matching
    if complete:assert set(q.slots_of(es))==raw
    evidence=[]
    for a,b in matching:
        r=(2*C-a-b-s)%16
        n=16*(max(300,4*(abs(s)+C+max(abs(v)for e in es for v in e)))//16+2)+r
        t=max(1-min(v for e in p.edges for v in e),max((abs(v)for e in es for v in e if v<0),default=1)+32);t+=(n-C-t)%8
        for nn in (n,n+48):
            x=(nn-s-g)//2;y=x+g;m=(nn-C-t)//8;j=(x-t-a)//8
            assert x+y==nn-s and (x,y)==(t+8*j+a,t+8*j+b) and 0<=j<=m
            fn=lambda h:nn-h if h>=0 else -h
            assert sum(Fraction(1,fn(v)**2-fn(w)**2)for v,w in es)==Fraction(1,x*x-y*y)
        evidence.append(dict(packet_edge=[a,b],n_mod_16=r,sample_n=n,sample_t=t,middle_gap=g))
    return dict(pole=s,residue=str(charge/4),middle_gap=g,classes=evidence)

def possible(C,fixed,K,extra_anchors=()):
    raw=q.PACKET.slots(C);missing=raw-set(q.slots_of(fixed));hh=[(u,v)for u,k in missing if not k for v,t in missing if t and u!=v and (v,u)not in fixed]
    old_low={(a,1)for a,b in fixed if a<0}|{(b,0)for a,b in fixed if b<0}
    options=set(hh)
    for u,k in missing:
        for l in range(1,K+1):
            e=(u,-l)if k==0 else (-l,u)
            if (-l,k)not in old_low and e[::-1]not in fixed:options.add(e)
    return missing,options

def solve(C,fixed,K,seconds,budget=None,hint=(),impose=None):
    start=time.monotonic();p=q.PACKET;fixed=set(fixed);missing,candidates=possible(C,fixed,K);po=defaultdict(list);locked=defaultdict(Fraction)
    for e in fixed:
        for z,w in q.poles(e):locked[z]+=w
    model=q.cp_model.CpModel();vs={e:model.new_bool_var('')for e in candidates}
    slot=defaultdict(list);low=defaultdict(list);pair=defaultdict(list)
    for (a,b),x in vs.items():
        (slot if a>=0 else low)[a,0].append(x);(slot if b>=0 else low)[b,1].append(x);pair[min(a,b),max(a,b)].append(x)
        for z,w in q.poles((a,b)):po[z].append((x,w))
    for bag in [*low.values(),*pair.values()]:model.add_at_most_one(bag)
    holes={}
    for s in missing:
        if budget is None:model.add_exactly_one(slot[s])
        else:
            v=model.new_bool_var('');holes[s]=v;model.add_exactly_one([v,*slot[s]])
    if budget is not None:model.add(sum(holes.values())<=budget);model.minimize(sum(holes.values()))
    if hint:
        old=set(hint);old_slots=set(q.slots_of(old))
        for e,x in vs.items():model.add_hint(x,int(e in old))
        for s,x in holes.items():model.add_hint(x,int(s not in old_slots))
    gaps={b-a for a,b in p.edges};defects={};D=defaultdict(list)
    zs=set(po)|{z for z,w in locked.items()if w}
    for z in zs:
        terms=po[z]
        if z%2==0:
            # Residual choices not lying between independent termwise extrema are impossible.
            lo=locked[z]+sum(min(w,0)for x,w in terms);hi=locked[z]+sum(max(w,0)for x,w in terms)
            for g in gaps:
                if impose is not None and (z//2,g) not in impose:continue
                if lo<=-Fraction(4,g)<=hi:
                    v=model.new_bool_var('');defects[z//2,g]=v;D[z].append((v,Fraction(4,g)))
        enforce(model,[*terms,*D[z]],locked[z])
    model.add_exactly_one(defects.values())
    # At a half-integer pole, none of the long bridges or the middle defect can contribute.
    half_es={e for e in candidates if min(e)>=0 and sum(e)%2}
    if half_es:
        good,_,ok=q.filter_arcs(half_es,defaultdict(Fraction,{z:w for z,w in locked.items()if z%2}))
        if not ok:model.add(False)
        for e in half_es-set(good):model.add(vs[e]==0)
    for n in range(3):
        def sig(a,b):
            d=b-a;T=a+b
            return (Fraction(1,d),Fraction(T,d),Fraction(T*T,d)+16*d)[n]
        base=[0,4*sum(1-2*k for u,k in p.slots(C)),16*sum((1-2*k)*u for u,k in p.slots(C))][n]
        base=Fraction(base)+sum(sig(a,b)for a,b in fixed if min(a,b)>=0)
        eq=[(v,sig(a,b))for (a,b),v in vs.items()if min(a,b)>=0]
        for (u,k),v in holes.items():eq.append((v,Fraction([0,4*(2*k-1),16*u*(2*k-1)][n])))
        for (s,g),v in defects.items():eq.append((v,Fraction(2*(2*s)**n,g)))
        enforce(model,eq,base)
    rec=dict(C=C,arcs=len(vs),defects=len(defects),fixed=len(fixed),free_slots=len(missing),budget=budget,K=K)
    while time.monotonic()-start<seconds:
        sl=q.cp_model.CpSolver();sl.parameters.num_workers=1;sl.parameters.max_time_in_seconds=max(.05,seconds-time.monotonic()+start)
        status=sl.status_name(sl.solve(model));rec['status']=status
        if status not in ('OPTIMAL','FEASIBLE'):break
        es=fixed|{e for e,v in vs.items()if sl.value(v)};omit=sorted(p.slots(C)-set(q.slots_of(es)));cy=p.cyclecuts(C,es)
        evidence=check(C,es,not omit);sel=next(k for k,v in defects.items()if sl.value(v));assert sel==(evidence['pole'],evidence['middle_gap'])
        data=dict(C=C,source=None,sink=None,remaining=len(omit),missing=omit,edges=sorted(es),cycles=cy,**evidence)
        if omit:rec.update(status='PARTIAL',data=data);break
        q.dump(q.OUTPUT/'raw-middle-cover.json',data);print('Full single-pole degree cover',C,len(cy),flush=True)
        if not cy:
            data['ports']=p.walk(C,es,None,None);data['upper_only']=True;q.dump(q.OUTPUT/'middle-cap.json',data);rec.update(status='ACCEPTED_UPPER',data=data);break
        for cut in cy:model.add_bool_or(vs[e].Not()for e in cut if e in vs)
    if 'status'not in rec:rec['status']='UNKNOWN'
    rec['seconds']=round(time.monotonic()-start,3);return rec

def main(a):
    p=q.PACKET=q.Packet(Path(a.packet));q.OUTPUT=Path(a.out);q.OUTPUT.mkdir(parents=True,exist_ok=True);rng=random.Random(a.seed);st=time.monotonic();pool={};best=1000
    def save(C,es,tag,info=None):
        nonlocal best
        es=frozenset(map(tuple,es));key=(C,es)
        if key in pool:return
        miss=p.slots(C)-set(q.slots_of(es));cy=p.cyclecuts(C,es)
        if info:check(C,es,not miss)
        else:q.validate_partial(C,es)
        pool[key]=(miss,cy,bool(info))
        if info:
            q.append(q.OUTPUT/'middle-partials.jsonl',info)
            if len(miss)<=best:
                best=len(miss);print('One-pole partial',C,len(miss),'cycles',len(cy),'n mod16',[v['n_mod_16']for v in info['classes']],flush=True)
    for f in a.warm:
        for d in input_rows(f):
            if d['C']<=a.max_C:save(d['C'],d['edges'],'warm',d if 'middle_gap'in d else None)
    done=set();counts=Counter()
    def attempt(C,fixed,budget,hint=(),selection=None):
        ky=(C,frozenset(fixed),budget,frozenset(selection or ()))
        if ky in done or time.monotonic()-st>=a.seconds:return
        done.add(ky);r=solve(C,fixed,a.K,min(a.per,a.seconds+st-time.monotonic()),budget,hint,selection);counts[r['status']]+=1
        data=r.pop('data',None);q.append(q.OUTPUT/'runs.jsonl',r)
        if data:
            save(C,data['edges'],'repair',data)
            if r['status']=='ACCEPTED_UPPER':raise SystemExit(0)
    for C,es in sorted(pool,key=lambda k:len(pool[k][0]))[:35]:
        attempt(C,es,None)
    if not pool:
        for C in a.centers:attempt(C,(),max(16,len(p.slots(C))//3))
    while time.monotonic()-st<a.seconds:
        if not pool:attempt(rng.choice(a.centers),(),rng.randrange(12,25));continue
        keys=sorted(pool,key=lambda k:len(pool[k][0])+rng.uniform(0,5)+.2*len(pool[k][1])-(1 if pool[k][2] else 0))
        C,es=rng.choice(keys[:min(18,len(keys))]);mi,cy,neutral_error=pool[C,es];vs=[x for x,d in mi]
        if C+8<=a.max_C and rng.random()<.15:
            newes=es|{(C-a,C-b)for a,b in p.edges};C+=8;es=frozenset(newes)
        if not vs:continue
        centroid=rng.choice(vs);mode=rng.randrange(4);noise=rng.uniform(2,18)
        def rank(e):
            high=[v for v in e if v>=0]
            if mode==0:return rng.random()
            if mode==1:return min(abs(v-centroid)for v in high)+rng.uniform(0,noise)
            if mode==2:return min(abs(v-u)for v in high for u in vs)+rng.uniform(0,noise)
            return min(abs(s/2-centroid)for s,w in q.poles(e))+rng.uniform(0,noise)
        n=rng.choice([1,1,2,2,3,4,5,6,8,11]);rem=set(sorted(es,key=rank)[:n])
        if cy and rng.random()<.5:rem.update(rng.choice(cut)for cut in cy)
        budget=None if rng.random()<.3 else max(0,len(mi)-rng.choice([-2,-1,0,1,1,2,3]))
        attempt(C,es-rem,budget,rem)
    print(json.dumps(dict(cases=len(done),statuses=counts,best_single_pole_holes=best,elapsed=round(time.monotonic()-st,3))),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--packet',required=True);p.add_argument('--out',required=True);p.add_argument('--warm',nargs='*',default=[]);p.add_argument('--centers',nargs='+',type=int,default=[25,30,34]);p.add_argument('--max-C',type=int,default=77);p.add_argument('--K',type=int,default=24);p.add_argument('--seconds',type=float,default=180);p.add_argument('--per',type=float,default=3);p.add_argument('--seed',type=int,default=166);main(p.parse_args())
