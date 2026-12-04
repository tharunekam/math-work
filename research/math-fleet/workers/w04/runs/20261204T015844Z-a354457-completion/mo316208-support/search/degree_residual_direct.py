"""Complete a signed neutral core using arbitrary direct edges and deferred digons."""
from collections import defaultdict
from math import lcm
from pathlib import Path
from itertools import combinations
import argparse,json,random,time
from direct_cap import cp_model,add_neutrality
from direct_long import poles,local_bad
from paired_cap import geometry
from translated_sat import cycle_sets
from three_bridge import pole_table


def solve(kept,rows,args,seconds):
    C,prefix,bulk,O,I,_=geometry(True,False)
    fixed=[e for j in kept for e in rows[j]]
    freeO=set(O)-{a for a,b in fixed}
    freeI=set(I)-{b for a,b in fixed}-{143}
    highO={a for a in freeO if a>=0}
    highI={b for b in freeI if b>=0}
    loO=freeO-highO
    loI=freeI-highI
    startF=sum(b<0 for a,b in fixed)-1
    startR=sum(a<0 for a,b in fixed)
    edges={(a,b)for a in highO for b in highI if a!=b}|{(a,b)for a in highO for b in loI}|{(a,b)for a in loO for b in highI}
    alltab=defaultdict(dict)
    for e in sorted(edges):
        for s,fr in poles(e):alltab[s][e]=fr
    prune=[]
    while True:
        bad=set();tables={}
        for p,tab in alltab.items():
            active={e:v for e,v in tab.items()if e in edges}
            if not active:continue
            den=lcm(*(v.denominator for v in active.values()))
            ws={e:int(v*den)for e,v in active.items()}
            tables[p]=(den,ws)
            # Opposite edges are deferred to the final explicit digon matching.
            bad|=local_bad(ws,den,True)
        prune.append(len(bad))
        if not bad:break
        edges-=bad
    m=cp_model.CpModel();out=defaultdict(list);inn=defaultdict(list)
    flags={e:m.new_bool_var('')for e in sorted(edges)}
    F=[];R=[]
    for (a,b),v in flags.items():
        out[a].append(v);inn[b].append(v)
        if b<0:F.append(v)
        if a<0:R.append(v)
        if a<b and (b,a)in flags:m.add_at_most_one(v,flags[b,a])
    for vs in out.values():m.add_at_most_one(vs)
    for vs in inn.values():m.add_at_most_one(vs)
    for den,ws in tables.values():
        if ws:add_neutrality(m,[(flags[e],w)for e,w in ws.items()],den)
    q=m.new_int_var(0,13,'n')
    m.add(startF+sum(F)==q);m.add(startR+sum(R)==q)
    sink={a:m.new_bool_var('')for a in highO}
    m.add_exactly_one(sink.values())
    for a in highO|highI:
        m.add(sum(out[a])-sum(inn[a])==(a in highO)-(a in highI)-sink.get(a,0))
        if a in sink:m.add(sum(out[a])+sink[a]<=1)
    lowdig={a:m.new_bool_var('')for a in loI&loO}
    m.add(sum(lowdig.values())<=1)
    for a,v in lowdig.items():
        m.add(sum(out[a])+v<=1);m.add(sum(inn[a])+v<=1)
    m.add(q+sum(lowdig.values())<=13)
    n=m.new_int_var(0,len(highI)//2,'digon_pairs')
    m.add(len(highI)-sum(sum(inn[a])for a in highI)==2*n+sum(lowdig.values()))
    solver=cp_model.CpSolver()
    solver.parameters.num_search_workers=1
    solver.parameters.max_time_in_seconds=seconds
    solver.parameters.random_seed=args.seed
    status=solver.solve(m)
    receipt={'kept':kept,'flags':len(flags),'pruned':prune,'seconds':round(solver.wall_time,3),'status':solver.status_name(status)}
    if status in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        chosen=[e for e,v in flags.items()if solver.value(v)]
        s=next(a for a,v in sink.items()if solver.value(v))
        pool=sorted(highI-{b for a,b in chosen})
        assert set(pool)==highO-{a for a,b in chosen}-{s}
        digons=[]
        for a,v in lowdig.items():
            if solver.value(v):
                b=pool.pop();digons.extend([(a,b),(b,a)])
        assert len(pool)%2==0
        for a,b in zip(pool[::2],pool[1::2]):digons.extend([(a,b),(b,a)])
        all_edges=prefix+fixed+chosen+digons
        assert not pole_table(all_edges)
        assert len(set(a for a,b in all_edges))==len(set(b for a,b in all_edges))==len(all_edges)
        assert {a for a in O if a>=0}-{a for a,b in fixed+chosen+digons}=={s}
        assert {b for b in I if b>=0}-{b for a,b in fixed+chosen+digons}=={143}
        cycles=cycle_sets(bulk+all_edges)
        result={'C':C,'source':143,'sink':s,'score':100,'edges':all_edges,'cycle_sizes':[len(x)for x in cycles],'direct_residual':chosen,'digons':digons,'kept_rows':kept}
        args.output.with_suffix('.full.json').write_text(json.dumps(result)+'\n')
        receipt['cycle_sizes']=result['cycle_sizes']
    return receipt


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--input',type=Path,required=True);p.add_argument('--core',type=Path,required=True);p.add_argument('--output',type=Path,required=True);p.add_argument('--total-seconds',type=int,default=200);p.add_argument('--each',type=float,default=6);p.add_argument('--max-release',type=int,default=3);p.add_argument('--seed',type=int,default=978)
    args=p.parse_args();rows=[];types=[]
    for line in args.input.read_text().splitlines()[1:]:
        typ,n,*es=map(int,line.split());types.append(typ);rows.append(list(zip(es[::2],es[1::2])))
    core=json.loads(args.core.read_text())['selected_rows'];start=time.monotonic();rng=random.Random(args.seed)
    with args.output.open('w')as f:
        for count in range(args.max_release+1):
            choices=list(combinations((j for j in core if types[j]!=1),count));rng.shuffle(choices)
            for drop in choices:
                remain=args.total_seconds-(time.monotonic()-start)
                if remain<=0:raise SystemExit(0)
                rec=solve([j for j in core if j not in drop],rows,args,min(args.each,remain))
                print(json.dumps(rec),file=f,flush=True)
                if 'cycle_sizes'in rec:print('complete degree',rec,flush=True);raise SystemExit(0)
