"""Pack neutral pole groups with exactly one authentic interior-edge residue."""
import argparse,json,time,random
from pathlib import Path
from fractions import Fraction
from collections import defaultdict,Counter
from itertools import combinations,product
import q7_long_search as q
from q7_middle_search import check,input_rows

def groups(es):
    by=defaultdict(set)
    for e in es:
        for z,w in q.poles(e):by[z].add(e)
    unused=set(es)
    while unused:
        queue=[next(iter(unused))];component=set()
        while queue:
            e=queue.pop()
            if e not in unused:continue
            unused.remove(e);component.add(e)
            for z,w in q.poles(e):queue.extend(by[z]&unused)
        yield component

def charge(es):
    rs=defaultdict(Fraction)
    for e in es:
        for z,w in q.poles(e):rs[z]+=w
    return {(z,w)for z,w in rs.items() if w}

def kernel(C,fixed,donors,K,arity,seconds,seed,acyclic):
    t0=time.monotonic();rg=random.Random(seed);p=q.PACKET;gaps={b-a for a,b in p.edges};targets={-Fraction(4,g):g for g in gaps}
    fix={e for r in fixed for e in r};used={(x,k)for e in fix for k,x in enumerate(e)};avail=p.slots(C)-used
    fixedcharge=charge(fix);assert len(fixedcharge)<=1;havefault=bool(fixedcharge);rr={}
    def add(es,defect=None):
        xs=tuple(sorted(es));cs=[(u,k)for e in xs for k,u in enumerate(e)]
        if len(cs)!=len(set(cs)) or any(t in used for t in cs) or any(u>=0 and (u,k)not in avail for u,k in cs):return
        if any((b,a)in fix or (b,a)in xs for a,b in xs):return
        if havefault and defect:return
        rr[xs]=defect
    for r in donors:
        co=charge(r);assert len(co)<=1
        if not co:add(r)
        else:
            z,w=next(iter(co));assert not z%2 and w in targets;add(r,(z//2,targets[w]))
    possible=defaultdict(lambda:defaultdict(list))
    for a,k in avail:
        if k:continue
        for b,z in avail:
            if not z or a==b or (b,a)in fix:continue
            possible[a+b][min(a,b),max(a,b)].append((a,b))
    patterns=defaultdict(lambda:defaultdict(list))
    for s,bags in possible.items():
        patterns[s][Fraction()].append(())
        for k in range(1,min(arity,len(bags))+1):
            for choice in combinations(bags.values(),k):
                for rs in product(*choice):
                    w=sum(Fraction(2,b-a)for a,b in rs)
                    if not w:add(rs)
                    elif not s%2 and w in targets and not havefault:add(rs,(s//2,targets[w]))
                    if not s%2:patterns[s][w].append(rs)
    centers={s//2 for s in possible if not s%2}
    def at(c,w):
        return patterns[2*c][w] if 2*c in patterns else ([()]if not w else [])
    shared=defaultdict(list)
    for u,k in avail:
        sign=1-2*k
        for l in {abs(u-v)for v in centers if v!=u}:
            if l>K or (-l,k)in used:continue
            e=(u,-l)if k==0 else (-l,u)
            if e[::-1]in fix:continue
            cs=[u-l,u+l];need=[Fraction(2*sign,l),-Fraction(2*sign,l)]
            normal=[at(c,w)for c,w in zip(cs,need)]
            for j in (0,1):
                # The uncovered pole at cs[j] has residue -need[j] after
                # its companion at the far pole has cancelled exactly.
                for far in normal[1-j]:
                    if len(far)<=2:shared[cs[j]].append((-need[j],(e,*far)))
            for x,y in product(*normal):add([e,*x,*y])
            if not havefault:
                for j in [0,1]:
                    other=normal[1-j]
                    if not other:continue
                    for z,g in targets.items():
                        fault=at(cs[j],need[j]+z)
                        for x,y in product(other,fault):add([e,*x,*y],(cs[j],g))
    for c,branches in shared.items():
        for (v,r),(w,t) in combinations(branches,2):
            if r[0]==t[0]:continue
            nets=v+w
            for comp in at(c,-nets):
                if len(comp)<=2:add([*r,*t,*comp])
            if not havefault:
                for target,g in targets.items():
                    for comp in at(c,target-nets):
                        if len(comp)<=2:add([*r,*t,*comp],(c,g))
        single=[(v,r)for v,r in branches if len(r)==2]
        for (v,r),(w,t),(z,b) in combinations(single,3):
            if len({r[0],t[0],b[0]})<3:continue
            val=v+w+z
            if not val:add([*r,*t,*b])
            elif not havefault and val in targets:add([*r,*t,*b],(c,targets[val]))
    m=q.cp_model.CpModel();vs={r:m.new_bool_var('') for r in rr};scol=defaultdict(list);pair=defaultdict(list);faultvars=[]
    for r,x in vs.items():
        for a,b in r:scol[a,0].append(x);scol[b,1].append(x);pair[min(a,b),max(a,b)].append(x)
        if rr[r]:faultvars.append(x)
    if not havefault:m.add_exactly_one(faultvars)
    for (u,k),b in scol.items():
        if u<0:m.add_at_most_one(b)
    for b in pair.values():
        if len(b)>1:m.add_at_most_one(b)
    holes={}
    for s in avail:
        x=m.new_bool_var('');holes[s]=x;m.add_exactly_one([x,*scol[s]])
    # Random lower-order weights diversify equal-quality packings.
    rnd={s:rg.randrange(0,15)for s in holes};B=15*len(avail)+1
    m.minimize(sum((B+rnd[s])*x for s,x in holes.items()))
    out=dict(status='UNKNOWN',rows=len(vs),fault_rows=len(faultvars),open=len(avail));cuts=0
    while True:
        rem=seconds-time.monotonic()+t0
        if rem<.03:break
        eng=q.cp_model.CpSolver();eng.parameters.max_time_in_seconds=rem;eng.parameters.random_seed=seed;eng.parameters.num_workers=1
        status=eng.status_name(eng.solve(m));out['status']=status
        if status not in ('OPTIMAL','FEASIBLE'):break
        chosen=[r for r,x in vs.items()if eng.value(x)];allrows=[*fixed,*chosen];es={e for r in allrows for e in r};missing=sorted(p.slots(C)-set(q.slots_of(es)));cy=p.cyclecuts(C,es)
        evidence=check(C,es,not missing)
        data=dict(C=C,edges=sorted(es),rows=allrows,cycles=cy,remaining=len(missing),missing=missing,**evidence)
        if not missing:
            q.dump(q.OUTPUT/'raw-middle-tiles.json',data)
            if not cy:
                data['ports']=p.walk(C,es,None,None);data['upper_only']=True;q.dump(q.OUTPUT/'middle-cap.json',data);raise SystemExit(0)
        if not cy or not acyclic:out['data']=data;break
        for cut in cy:
            subset=[vs[r].Not() for r in chosen if set(r)&set(cut)];m.add_bool_or(subset)
        cuts+=len(cy)
    out['cycle_cuts']=cuts;return out

def main(a):
    p=q.PACKET=q.Packet(Path(a.packet));q.OUTPUT=Path(a.out);q.OUTPUT.mkdir(parents=True,exist_ok=True);st=time.monotonic();rng=random.Random(a.seed);pool={};small=1000;acybest=1000;counts=Counter()
    def register(C,rs,incoming=None):
        nonlocal small,acybest
        packed=tuple(tuple(sorted(map(tuple,r)))for r in rs);es=frozenset(e for r in packed for e in r);k=(C,es)
        if k in pool:return
        ms=p.slots(C)-set(q.slots_of(es));cy=p.cyclecuts(C,es);pool[k]=(packed,ms,cy,bool(charge(es)))
        if incoming:
            if len(ms)<=small+2 or (not cy and len(ms)<=acybest+2):q.append(q.OUTPUT/'packings.jsonl',incoming)
            if len(ms)<small or (not cy and len(ms)<acybest):
                small=min(small,len(ms));acybest=min(acybest,len(ms))if not cy else acybest
                print('single pole',C,len(ms),'cycles',len(cy),'acyclic best',acybest,flush=True)
    for f in a.files:
        for d in input_rows(f):
            C=d['C'];es=set(map(tuple,d['edges']))
            if C>a.max_C or len(p.slots(C)-set(q.slots_of(es)))>18:continue
            rs=d.get('rows',d.get('groups'))
            if not rs:rs=list(groups(es))
            register(C,rs)
    small=min((len(m) for r,m,c,charged in pool.values() if charged),default=1000)
    acybest=min((len(m) for r,m,c,charged in pool.values() if charged and not c),default=1000)
    seen=set();counter=0
    while time.monotonic()-st<a.seconds:
        acy=rng.random()<.45
        ks=sorted(pool,key=lambda k:len(pool[k][1])+rng.uniform(0,5)+(3 if acy else .1)*len(pool[k][2])-(1 if pool[k][3]else 0));C,es=rng.choice(ks[:min(len(ks),16)])
        rs,ms,cy,hf=pool[C,es];target=rng.choice(tuple(ms))[0];n=min(len(rs),rng.choice([1,2,3,3,4,4,5,6,7]));mode=rng.randrange(4)
        def rank(r):
            vv=[u for e in r for u in e if u>=0]
            if mode==0:return rng.random()
            if mode==1:return min(abs(u-target)for u in vv)+rng.uniform(0,18)
            if mode==2:return min(abs(u-v)for u in vv for v,d in ms)+rng.uniform(0,15)
            return abs(sum(vv)/len(vv)-target)+rng.uniform(0,24)
        rem=set(sorted(rs,key=rank)[:n])
        if hf and rng.random()<.55:
            rem.update(r for r in rs if charge(r))
        if acy:
            for c in cy:
                ch=[r for r in rs if set(r)&set(c)]
                if ch:rem.add(rng.choice(ch))
        fixed=[r for r in rs if r not in rem];key=C,frozenset(fixed),acy
        if key in seen:continue
        seen.add(key);free=len(p.slots(C)-set(q.slots_of({e for r in fixed for e in r})))
        if free>55:continue
        res=kernel(C,fixed,rem,a.K,a.arity,min(a.per,a.seconds+st-time.monotonic()),rng.randrange(100000),acy);counts[res['status']]+=1;counter+=1
        d=res.get('data')
        if d:register(C,d['rows'],d)
    print(json.dumps({'states':len(pool),'cases':counter,'best':small,'acyclic_best':acybest,'statuses':counts,'seconds':round(time.monotonic()-st,2)}),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('files',nargs='+');p.add_argument('--packet',required=True);p.add_argument('--out',required=True);p.add_argument('--max-C',type=int,default=73);p.add_argument('--seconds',type=float,default=220);p.add_argument('--per',type=float,default=1.4);p.add_argument('--arity',type=int,default=3);p.add_argument('--K',type=int,default=70);p.add_argument('--seed',type=int,default=1063);main(p.parse_args())
