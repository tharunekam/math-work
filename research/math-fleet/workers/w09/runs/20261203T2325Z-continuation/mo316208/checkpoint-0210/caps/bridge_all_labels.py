"""Unbounded positive low labels for completing a fixed neutral high packing."""
import argparse,json,math,time
from collections import defaultdict, Counter
from fractions import Fraction
from functools import cache
from pathlib import Path
from bridge_local_cp import validate_partial,poles
from bridge_residues import verify,strand_map,full_slots,slots_of,moduli
from bridge_cp import cp_model
from diagram_cap import blocked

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
    st=time.monotonic();es=set(map(tuple,es));ss=slots_of(es);assert len(ss)==len(set(ss)) and set(ss)<=full_slots(C)
    missing=full_slots(C)-set(ss);locked=defaultdict(Fraction)
    for e in es:
        for z,v in poles(e):locked[z]+=v
    anchors={z//2 for z,v in locked.items() if v and z%2==0}
    candidates,counts=admissible(missing,es,anchors,max_label)
    from bridge_constraints import filter_arcs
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
            old=set(old);m.add_bool_or([x.Not() if e in old else x for e,x in vars.items()])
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
        covers+=1;add={e for e,x in vars.items() if sl.value(x)};full=es|add;cyc=blocked(C,full,0)
        sources=[u for u,x in ends[1] if sl.value(x)];sinks=[u for u,x in ends[0] if sl.value(x)]
        if budget is not None and (len(sources)>1 or len(sinks)>1 or set(sources)&set(sinks)):
            validate_partial(C,full)
            return dict(status='PARTIAL',edges=sorted(full),cycles=len(cyc),missing=len(sources)+len(sinks))
        src=next(iter(sources),None);snk=next(iter(sinks),None)
        info=verify(C,full,src,snk,True,True,True,True)
        if not cyc:
            witness={'C':C,'source':src,'sink':snk,'edges':sorted(full),'added':sorted(add),'ports':strand_map(C,full,src,snk),**info};status='SAT';break
        for cy in cyc:m.add_bool_or([vars[e].Not() for e in cy if e in vars])
    return dict(C=C,missing=len(missing),arcs=len(candidates),long_arcs=sum(min(e)<0 for e in candidates),low_labels=sorted({-min(e) for e in candidates if min(e)<0}),degree_covers=covers,status=status,seconds=round(time.monotonic()-st,3),witness=witness,**counts)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('file');p.add_argument('--maxholes',type=int,default=11);p.add_argument('--seconds',type=float,default=30);p.add_argument('--out',required=True);a=p.parse_args()
    for q in sorted((json.loads(l) for l in Path(a.file).read_text().splitlines()),key=lambda q:q['remaining']):
        if q['remaining']>a.maxholes:continue
        r=run(q['C'],q['edges'],a.seconds);print(json.dumps({k:v for k,v in r.items()if k!='witness'}),flush=True)
        with open(a.out,'a')as f:print(json.dumps(r),file=f)
        if r['witness']:break
