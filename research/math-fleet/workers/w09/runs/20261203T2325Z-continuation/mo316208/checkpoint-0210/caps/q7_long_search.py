"""Search finite reflected periodic upper caps with symbolic high/low bridges.

Only Python's standard library and ortools==9.15.6755 are required. All returned
degree covers undergo independent exact rational and graph checks.
"""
from __future__ import annotations
import argparse, hashlib, json, math, random, sys, time
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import lcm
from pathlib import Path
from ortools.sat.python import cp_model


def dump(path,data):
    path.write_text(json.dumps(data,indent=2)+'\n')

def append(path,data):
    with path.open('a') as fp:print(json.dumps(data,separators=(',',':')),file=fp,flush=True)

def slots_of(edges):
    return [(a,0) for a,b in edges if a>=0]+[(b,1) for a,b in edges if b>=0]

def poles(e):
    a,b=e
    if min(a,b)>=0:return [(a+b,Fraction(2,b-a))]
    u,l,z=(a,-b,1) if b<0 else (b,-a,-1)
    return [(2*(u+l),Fraction(2*z,l)),(2*(u-l),-Fraction(2*z,l))]

class Packet:
    def __init__(self,path):
        raw=json.loads(path.read_text());self.p=raw['period'];self.edges=list(map(tuple,raw['edges']))
        p=self.p;es=self.edges;self.rule={a%p:(a,b)for a,b in es}
        assert len(es)==len(self.rule)==len({b%p for a,b in es})==p
        assert all(sum(Fraction(1,b-a)for a,b in es if a+b==s)==0 for s in {a+b for a,b in es})
        self.rwind={};self.cycles=[];todo=set(self.rule)
        while todo:
            r=min(todo);y=r;rs=[]
            while y%p in todo:
                rr=y%p;todo.remove(rr);rs.append(rr);a,b=self.rule[rr];y+=b-a
            assert y%p==r;w=(y-r)//p;assert w!=0
            self.cycles.append((r,w))
            for x in rs:self.rwind[x]=(r,w)
        assert sum(w for r,w in self.cycles)==1
        self.minC=max(max(e)for e in es);self.jump=max(abs(a-b)for a,b in es)
        self.sha=hashlib.sha256(path.read_bytes()).hexdigest()

    def slots(self,C):
        assert C>=self.minC
        return {(u,k)for e in self.edges for k in (0,1)for u in range(C-e[k]-self.p,-1,-self.p)}

    def cyclecuts(self,C,es):
        roof=max(v for v,k in self.slots(C));limit=roof+self.p*self.jump+1
        nxt=dict(es);assert len(nxt)==len(es)
        for u in range(limit+1):
            a,b=self.rule[(C-u)%self.p]
            if (u-C+a)//self.p>=0:
                assert u not in nxt;nxt[u]=u+a-b
        remain=set(nxt);found=[]
        while remain:
            y=next(iter(remain));path=[];at={}
            while y in remain:remain.remove(y);at[y]=len(path);path.append(y);y=nxt[y]
            if y in at:
                edges=[(u,nxt[u]) for u in path[at[y]:] if (u,nxt[u])in es];assert edges;found.append(edges)
        return found

    def walk(self,C,es,src,sink):
        out=dict(es);loout={-a for a,b in es if a<0};loin={-b for a,b in es if b<0}
        roof=max(v for v,k in self.slots(C));limit=roof+self.p*self.jump+1
        base=3+(limit+abs(C)+self.jump)//self.p
        starts={f'up{r}.{j}':C-r+self.p*(((base+w-1)//w)*w-j) for r,w in self.cycles if w>0 for j in range(w)}
        starts.update({f'low{l}':-l for l in loout-loin})
        if src is not None:starts['source']=src
        covered=set();tails={}
        for key,u in starts.items():
            visited=set()
            while True:
                if u==sink:dst='sink';break
                if u<0 and -u in loin-loout:dst=f'low{-u}';break
                if u>=0:
                    y=C-u;r,w=self.rwind[y%self.p]
                    if u>limit and y%self.p==r and w<0:dst=f'down{r}.{((y-r)//self.p)%(-w)}';break
                assert u not in visited;visited.add(u)
                if u in out:covered.add(u);u=out[u]
                else:
                    assert u>=0;a,b=self.rule[(C-u)%self.p];assert (u-C+a)//self.p>=0;u=u+a-b
            tails[key]=dst
        assert len(set(tails.values()))==len(tails) and covered==set(out)
        return tails

def validate_partial(C,es):
    ss=slots_of(es);assert len(ss)==len(set(ss)) and set(ss)<=PACKET.slots(C)
    assert all(a!=b and (b,a)not in es for a,b in es)
    assert len({a for a,b in es if a<0})==sum(a<0 for a,b in es)
    assert len({b for a,b in es if b<0})==sum(b<0 for a,b in es)
    charge=defaultdict(Fraction)
    for e in es:
        for z,w in poles(e):charge[z]+=w
    assert not any(charge.values())
    return PACKET.slots(C)-set(ss)

def verify(C,es,src,sink,*unused):
    cuts=validate_partial(C,es)
    assert cuts==({(src,1)} if src is not None else set())|({(sink,0)} if sink is not None else set())
    assert src is None or sink is None or src!=sink
    return dict(low_in=sorted(-b for a,b in es if b<0),low_out=sorted(-a for a,b in es if a<0),nonzero_residues=0)

def moduli(weights, common):
    rem = common
    result = []
    p = 2
    while rem != 1:
        q = 1
        while rem % p == 0:
            q *= p
            rem //= p
        if q > 1:
            result.append(q)
        p += 1
    # Congruences modulo common force the reciprocal sum to be an integer.
    # This extra modulus exceeds the harmonic sum and is coprime to common.
    r = 2
    while r * common <= sum(weights.values()) or math.gcd(r, common) != 1:
        r += 1
    return result + [r]



def filter_arcs(es,locked):
    original=set(es);candidates=set(es);steps=0
    def collide(a,b):
        return a[0]==b[0] or a[1]==b[1] or a==b[::-1]
    while True:
        steps+=1;by=defaultdict(list)
        for e in candidates:
            for z,w in poles(e):by[z].append((e,w))
        remove=set()
        for z in set(by)|{z for z,v in locked.items()if v}:
            terms=by[z];q=locked[z]
            if not terms:
                if q:return [],steps,False
                continue
            den=lcm(q.denominator,*(v.denominator for e,v in terms));target=-int(q*den)
            groups=defaultdict(list)
            for e,w in terms:
                a,b=e
                key=('long',-min(e)) if min(e)<0 else ('high',min(e),max(e))
                groups[key].append((e,int(den*w)))
            groups=list(groups.values());opts=[]
            for g in groups:
                choices=[(0,())]+[(w,(e,)) for e,w in g]
                choices.extend((w+v,(e,f))for (e,w),(f,v) in combinations(g,2) if not collide(e,f))
                opts.append(choices)
            mods=moduli(dict(enumerate([abs(target),*(abs(w) for g in groups for e,w in g)])),den)
            for md in mods:
                # Empty group or one whose every option is zero mod md needs no DP.
                ix=[i for i,g in enumerate(opts) if any(w%md for w,es in g)]
                mask=(1<<md)-1
                def rot(x,n):
                    k=n%md;return ((x<<k)|(x>>(md-k)))&mask
                front=[1]
                for i in ix:
                    b=0
                    for w in {w%md for w,es in opts[i]}:b|=rot(front[-1],w)
                    front.append(b)
                if not front[-1]>>(target%md)&1:return [],steps,False
                back=1<<(target%md)
                for j in range(len(ix)-1,-1,-1):
                    i=ix[j];new=[(w,es)for w,es in opts[i] if rot(front[j],w)&back]
                    opts[i]=new;b=0
                    for w in {w%md for w,es in new}:b|=rot(back,-w)
                    back=b
            for g,options in zip(groups,opts):
                supported={e for w,es in options for e in es}
                remove.update(e for e,w in g if e not in supported)
        if not remove:return sorted(candidates),steps,True
        candidates-=remove

def all_divisors_at(u,us):
    fs=Counter()
    for v in us-{u}:
        local=Counter();d=abs(v-u);p=2
        while p*p<=d:
            while d%p==0:local[p]+=1;d//=p
            p+=1
        if d>1:local[d]+=1
        for p,k in local.items():fs[p]=max(fs[p],k)
    divs=[1]
    for p,k in fs.items():
        old=divs[:];q=1
        for _ in range(k):
            q*=p;divs.extend(x*q for x in old)
    return divs

def admissible(missing,es,anchors=(),max_label=None):
    inc=[u for u,k in missing if k==1]
    hh={(a,b) for a,k in missing if k==0 for b in inc if a!=b and (b,a) not in es}
    mids={(a+b)//2 for a,b in hh if not (a+b)%2}|set(anchors)
    us={u for u,t in missing};by_z=defaultdict(list)
    for u in us:
        for l in (all_divisors_at(u,us) if max_label is None else range(1,max_label+1)):
            by_z[u-l].append(u);by_z[u+l].append(u)
    domains=defaultdict(set)
    for z,vs in by_z.items():
        if z in mids or len(vs)<2:continue
        M=math.lcm(*(abs(z-u) for u in vs));ws=[M//(z-u) for u in vs]
        choices=[[k for k in [0,1] if (u,k) in missing] for u in vs]
        opts=[[0,*[(1-2*k)*w for k in ks]] for ks,w in zip(choices,ws)]
        front=[{0}]
        for os in opts:
            front.append({b+e for b in front[-1] for e in os})
            if len(front[-1])>3000:break
        if len(front[-1])>3000:
            # A safe over-approximation. The joint integer model checks these poles.
            for j,u in enumerate(vs):
                for k in choices[j]:domains[u,k].add(z)
            continue
        back={0}
        for j in range(len(vs)-1,-1,-1):
            for k in choices[j]:
                w=(1-2*k)*ws[j]
                if any(-v-w in back for v in front[j]):domains[vs[j],k].add(z)
            back={b+e for b in back for e in opts[j]}
    all_edges=set(hh)
    used={(a,1) for a,b in es if a<0}|{(b,0)for a,b in es if b<0}
    for u,k in missing:
        zs=mids|domains[u,k]
        for z in zs:
            if z<=u or 2*u-z not in zs:continue
            l=z-u
            if max_label is not None and l>max_label:continue
            if (-l,k) in used:continue
            e=(u,-l) if k==0 else (-l,u)
            if (e[1],e[0]) not in es:all_edges.add(e)
    return sorted(all_edges),dict(divisor_poles=len(by_z),candidate_HH_midpoints=len(mids),pure_long_poles=len(set().union(*domains.values())) if domains else 0)

def run(C,es,seconds,budget=None,max_label=None,old=()):
    st=time.monotonic();es=set(map(tuple,es));ss=slots_of(es);assert len(ss)==len(set(ss)) and set(ss)<=PACKET.slots(C)
    missing=PACKET.slots(C)-set(ss);locked=defaultdict(Fraction)
    for e in es:
        for z,v in poles(e):locked[z]+=v
    anchors={z//2 for z,v in locked.items() if v and z%2==0}
    candidates,counts=admissible(missing,es,anchors,max_label)
    counts['initial_arcs']=len(candidates);candidates,iterations,supported=filter_arcs(candidates,locked);counts['support_rounds']=iterations
    m=cp_model.CpModel();
    if not supported:m.add(False)
    vars={e:m.new_bool_var('') for e in candidates}
    slot=defaultdict(list);low=defaultdict(list);pair=defaultdict(list);co=defaultdict(list)
    for (a,b),x in vars.items():
        (slot if a>=0 else low)[a,0].append(x)
        (slot if b>=0 else low)[b,1].append(x)
        pair[min(a,b),max(a,b)].append(x)
        for z,w in poles((a,b)):co[z].append((x,w))
    if budget is None and not any(min(e)<0 for e in es):m.add(sum(x for e,x in vars.items()if min(e)<0)>=1)
    for ch in [*low.values(),*pair.values()]:m.add_at_most_one(ch)
    ends=defaultdict(list)
    for u,k in missing:
        h=m.new_bool_var('');ends[k].append((u,h));m.add_exactly_one([h,*slot[u,k]])
    if budget is None:
        for hs in ends.values():m.add_at_most_one(x for _,x in hs)
        for u in set(a for a,q in missing):
            hs=[x for bag in ends.values()for i,x in bag if i==u]
            if len(hs)==2:m.add_at_most_one(hs)
    else:
        omissions=sum(x for bag in ends.values()for i,x in bag)
        m.add(omissions<=budget);m.minimize(omissions)
        # Exclude an unchanged packing so a level move can diversify the search.
        if old:
            old=set(old)
            for e,x in vars.items():m.add_hint(x,int(e in old))
            occupied=set(slots_of(old))
            for d,bg in ends.items():
                for u,x in bg:m.add_hint(x,int((u,d)not in occupied))
    for z in set(co)|{z for z,v in locked.items()if v}:
        terms=co[z];v=locked[z];M=math.lcm(v.denominator,*(w.denominator for x,w in terms))
        weights=[int(w*M)for x,w in terms];xs=[x for x,w in terms];rhs=-int(v*M)
        if sum(abs(w)for w in weights)+abs(rhs)<2**60:
            m.add(cp_model.LinearExpr.weighted_sum(xs,weights)==rhs)
        else:
            for md in moduli(dict(enumerate([abs(rhs),*map(abs,weights)])),M):
                ws=[((w+md//2)%md)-md//2 for w in weights];target=rhs%md
                lim=sum(map(abs,ws))+md;helper=m.new_int_var(-lim//md,lim//md+1,'')
                m.add(cp_model.LinearExpr.weighted_sum(xs,ws)==md*helper+target)
    covers=0;status='UNKNOWN';witness=None
    while time.monotonic()-st<seconds:
        sl=cp_model.CpSolver();sl.parameters.max_time_in_seconds=max(.01,seconds-time.monotonic()+st);sl.parameters.num_workers=1
        status=sl.status_name(sl.solve(m))
        if status not in ('FEASIBLE','OPTIMAL'):break
        covers+=1;add={e for e,x in vars.items() if sl.value(x)};full=es|add;cyc=PACKET.cyclecuts(C,full)
        sources=[u for u,x in ends[1] if sl.value(x)];sinks=[u for u,x in ends[0] if sl.value(x)]
        if budget is not None and (len(sources)>1 or len(sinks)>1 or set(sources)&set(sinks)):
            validate_partial(C,full)
            return dict(status='PARTIAL',edges=sorted(full),cycles=len(cyc),missing=len(sources)+len(sinks))
        src=next(iter(sources),None);snk=next(iter(sinks),None)
        info=verify(C,full,src,snk,True,True,True,True)
        first={'C':C,'source':src,'sink':snk,'edges':sorted(full),'cycles':cyc,**info}
        if not any(min(e)<0 for e in full):
            m.add_bool_or([vars[e].Not()for e in add]);continue
        key=hashlib.sha256(repr(sorted(full)).encode()).hexdigest()[:12]
        dump(OUTPUT/f'cover-{C}-{key}.json',first)
        print(f'Degree cover C={C}, cycles={len(cyc)}, hash={key}',flush=True)
        if not cyc:
            witness={'C':C,'source':src,'sink':snk,'edges':sorted(full),'added':sorted(add),'ports':PACKET.walk(C,full,src,snk),**info};status='SAT';break
        for cy in cyc:m.add_bool_or([vars[e].Not() for e in cy if e in vars])
    return dict(C=C,missing=len(missing),arcs=len(candidates),long_arcs=sum(min(e)<0 for e in candidates),low_labels=sorted({-min(e) for e in candidates if min(e)<0}),degree_covers=covers,status=status,seconds=round(time.monotonic()-st,3),witness=witness,**counts)

def domain_limit(missing,cap):
    us={u for u,d in missing};estimate=0
    for u in us:
        factors=Counter()
        for v in us-{u}:
            local=Counter();n=abs(u-v);p=2
            while p*p<=n:
                while n%p==0:local[p]+=1;n//=p
                p+=1
            if n>1:local[n]+=1
            for p,k in local.items():factors[p]=max(factors[p],k)
        estimate+=2*math.prod(k+1 for k in factors.values())
        if estimate>cap:return False
    return True

def bulk_part(C):
    need=PACKET.slots(C);es=set()
    for u,k in need:
        if k:continue
        a,b=PACKET.rule[(C-u)%PACKET.p];v=u+a-b
        if (v,1)in need:es.add((u,v))
    return es

def execute(a):
    global PACKET,OUTPUT
    PACKET=Packet(Path(a.packet));OUTPUT=Path(a.out);OUTPUT.mkdir(parents=True,exist_ok=True)
    start=time.monotonic();endtime=start+a.seconds;rg=random.Random(a.seed);pool={};done=set();attempt=0
    centers=sorted({c for c in a.centers if PACKET.minC<=c<=a.max_C})
    if not centers:raise ValueError('no admissible C in requested range')
    def state(C,es,source):
        es=frozenset(map(tuple,es));k=(C,es)
        if k in pool:return
        miss=validate_partial(C,es);cycles=PACKET.cyclecuts(C,es);pool[k]=(miss,cycles)
        if source!='load':
            data=dict(C=C,remaining=len(miss),missing=sorted(miss),cycles=len(cycles),source=source,edges=sorted(es))
            append(OUTPUT/'partials.jsonl',data)
            b=min(len(m)for m,_ in pool.values())
            if len(miss)<=b:print(f'Partial C={C} has {len(miss)} open slots and {len(cycles)} cycles',flush=True)
    oldfile=OUTPUT/'partials.jsonl'
    if oldfile.exists():
        for line in oldfile.read_text().splitlines():
            if line.strip():
                d=json.loads(line);state(d['C'],d['edges'],'load')
    for file in a.warm:
        for line in Path(file).read_text().splitlines():
            d=json.loads(line);state(d['C'],d['edges'],'load')
    def attempt_case(C,fixed,budget,old,kind):
        nonlocal attempt
        if time.monotonic()>=endtime:return
        fixed=frozenset(fixed);remaining=PACKET.slots(C)-set(slots_of(fixed))
        unbounded=domain_limit(remaining,a.divisor_entries)
        lm=None if unbounded else a.lowmax
        key=(C,fixed,budget,lm)
        if key in done:return
        done.add(key);attempt+=1
        seconds=min(a.per,endtime-time.monotonic())
        rr=run(C,fixed,seconds,budget,lm,old)
        log=dict(case=attempt,C=C,kind=kind,free_slots=len(remaining),fixed_edges=len(fixed),max_holes=budget,low_bound=lm,status=rr['status'])
        for k in ('arcs','long_arcs','initial_arcs','support_rounds','degree_covers','seconds','divisor_poles'):
            if k in rr:log[k]=rr[k]
        append(OUTPUT/'runs.jsonl',log)
        if rr['status']=='PARTIAL':state(C,rr['edges'],kind)
        if rr.get('witness'):
            dump(OUTPUT/'witness.json',rr['witness'])
            print('Verified complete upper cap',flush=True);raise SystemExit(0)
    def lifted(C,es,q):
        return set(es)|{(C+j*PACKET.p-a,C+j*PACKET.p-b)for j in range(q)for a,b in PACKET.edges}
    # An actual frozen half-line continuation, including incomplete neutral groups.
    # Process these small interfaces first, for independent residue-phase choices.
    for C in centers:
        if time.monotonic()>=endtime:break
        es=bulk_part(C);attempt_case(C,es,None,(),'unchanged tail')
    # Obtain constructive starting states from the smaller full interfaces.
    for C in centers[:min(9,len(centers))]:
        if time.monotonic()>=endtime:break
        attempt_case(C,(),max(16,len(PACKET.slots(C))//3),(),'packing')
        if len(pool)>=6:break
    while time.monotonic()<endtime:
        if pool and rg.random()<.77:
            options=sorted(pool,key=lambda s:len(pool[s][0])+rg.uniform(0,5)+.45*len(pool[s][1]))
            C,es=rg.choice(options[:min(12,len(options))]);miss,cycles=pool[C,es];cur=len(miss)
            if C+PACKET.p<=a.max_C and rg.random()<.30:
                q=rg.randint(1,min(3,(a.max_C-C)//PACKET.p));expanded=lifted(C,es,q);C+=q*PACKET.p;es=frozenset(expanded)
                assert validate_partial(C,es)==miss
            if not es:continue
            focus=rg.choice(sorted(miss))[0] if miss else 0;mode=rg.randrange(4);noise=rg.uniform(2,18)
            def rank(e):
                if mode==0:return rg.random()
                high=[v for v in e if v>=0]
                if mode==1:return min(abs(v-focus)for v in high)+rg.uniform(0,noise)
                if mode==2:return min(abs(v-u)for v in high for u,k in miss)+rg.uniform(0,noise)
                return min(abs(z/2-focus)for z,w in poles(e))+rg.uniform(0,noise)
            n=rg.choice([1,2,3,4,5,6,8,10,12]);release=set(sorted(es,key=rank)[:n])
            if cycles and rg.random()<.75:release.update(rg.choice(cy) for cy in cycles)
            b=None if rg.random()<.25 else max(2,cur-rg.choice([-2,-1,0,1,2,3]))
            attempt_case(C,es-release,b,release,'local repair')
        else:
            C=rg.choice(centers);fixed=bulk_part(C)
            if rg.random()<.72:
                n=rg.choice([1,2,3,4,5,7,10]);removed=set(rg.sample(sorted(fixed),min(n,len(fixed))));fixed-=removed
            else:fixed=set()
            b=None if rg.random()<.5 else rg.randint(7,15)
            attempt_case(C,fixed,b,(),'bulk repair')
    best=min((len(v[0])for v in pool.values()),default=None)
    receipt=dict(status='TIMEOUT_NO_VERIFIED_CAP',elapsed=round(time.monotonic()-start,3),cases=attempt,partial_states=len(pool),best_open_slots=best,packet_sha256=PACKET.sha,seed=a.seed)
    dump(OUTPUT/'receipt.json',receipt);print(json.dumps(receipt),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--packet',required=True);p.add_argument('--out',required=True)
    p.add_argument('--seconds',type=float,default=2400);p.add_argument('--per',type=float,default=10)
    p.add_argument('--max-C',type=int,default=95);p.add_argument('--lowmax',type=int,default=40)
    p.add_argument('--divisor-entries',type=int,default=800000)
    p.add_argument('--centers',type=int,nargs='+',default=[25,26,27,28,29,30,31,32,33,37,41,45,49,53,61,69,77,85,93])
    p.add_argument('--seed',type=int,default=7301);p.add_argument('--warm',nargs='*',default=[])
    execute(p.parse_args())
