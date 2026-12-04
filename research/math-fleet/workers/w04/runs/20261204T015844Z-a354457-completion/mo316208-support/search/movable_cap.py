"""Construct a C181 cap with fixed F82,R87 and one movable neutral F(u,1)."""
from collections import defaultdict
import argparse,json
from pathlib import Path
from direct_cap import BRIDGES,prepare,restrict_group,add_neutrality,cp_model
from prime_channel import strengthen
from wide_extension import midpoint_candidates
from three_bridge import pole_table
from translated_sat import cycle_sets


def run(args):
    BRIDGES['f82r87']=BRIDGES['f82r87f9'][:6]
    C,fixed,bulk,O,I=prepare('f82r87')
    assert not any(a==-2 or b==-2 for a,b in fixed)
    choices={}
    for u in O:
        tile=[(u,-2),(u+3,u+1),(u-3,u-1)]
        outs={a for a,b in tile};ins={b for a,b in tile if b>=0}
        if u%2!=1 or u<3 or not outs<=O.keys() or not ins<=I.keys() or 131 in outs or 143 in ins:continue
        if cycle_sets(bulk+fixed+tile):continue
        assert not pole_table(tile);choices[u]=tile
    assert len(choices)==40
    model=cp_model.CpModel();centers={u:model.new_bool_var(f'c{u}') for u in choices};model.add_exactly_one(centers.values())
    by_out=defaultdict(list);by_in=defaultdict(list);routes=defaultdict(list)
    for u,tile in choices.items():
        for a,b in tile:
            by_out[a].append(centers[u]);routes[O[a],I[b] if b>=0 else 0].append(centers[u])
            if b>=0:by_in[b].append(centers[u])
    arcs={}
    groups,_=midpoint_candidates(O,I)
    for _,raw in sorted(groups.items()):
        local=[(a,b)for a,b in raw if O[a]!=I[b] and a!=131 and b!=143]
        weights,scale=restrict_group(local)
        if not weights:continue
        terms=[]
        for (a,b),weight in weights.items():
            flag=model.new_bool_var('');arcs[a,b]=flag;by_out[a].append(flag);by_in[b].append(flag);routes[O[a],I[b]].append(flag);terms.append((flag,weight))
            if (b,a)in arcs:model.add_at_most_one(flag,arcs[b,a])
        add_neutrality(model,terms,scale)
        if args.primes:strengthen(model,weights,scale,arcs)
    sources={b:model.new_bool_var('')for b in I};sinks={a:model.new_bool_var('')for a in O}
    model.add(sources[143]==1);model.add(sinks[131]==1)
    for b,flag in sources.items():model.add_exactly_one([*by_in[b],flag]);routes[0,I[b]].append(flag)
    for a,flag in sinks.items():model.add_exactly_one([*by_out[a],flag]);routes[O[a],0].append(flag)
    # All allowed bridges remove one more odd OUT than IN, balancing the remaining high parity counts.
    model.add(sum(f for v,f in sources.items()if v%2)-sum(f for v,f in sinks.items()if v%2)==4*model.new_int_var(-26,26,''))
    all_nodes=set(O.values())|set(I.values());
    for c in all_nodes-set(I.values()):routes[0,c].append(1)
    for c in all_nodes-set(O.values()):routes[c,0].append(1)
    assembled=[]
    for (a,b),flags in routes.items():
        if len(flags)==1:selector=flags[0]
        else:selector=model.new_bool_var('');model.add(selector==sum(flags))
        assembled.append((a,b,selector))
    model.add_multiple_circuit(assembled)
    count=model.new_int_var(0,100,'matched_high_arcs');model.add(count==sum(arcs.values()))
    if args.full:model.add(count==100)
    else:model.maximize(count)
    if args.hint:
        hint=json.loads(args.hint.read_text());u=hint.get('center',9);es={tuple(e)for e in hint['hh_edges']};assert es<=arcs.keys()
        for center,flag in centers.items():model.add_hint(flag,center==u)
        for edge,flag in arcs.items():model.add_hint(flag,edge in es)
        covered=es|set(choices[u]);usedO={a for a,b in covered};usedI={b for a,b in covered}
        for a,flag in sinks.items():model.add_hint(flag,a not in usedO)
        for b,flag in sources.items():model.add_hint(flag,b not in usedI)
        model.add_hint(count,len(es))
    assert not model.validate(),model.validate()
    solver=cp_model.CpSolver();solver.parameters.max_time_in_seconds=args.seconds;solver.parameters.num_search_workers=args.threads;solver.parameters.random_seed=args.seed
    report={'C':C,'potential_centers':sorted(choices),'hh_arc_count':len(arcs),'source':143,'sink':131,'seconds':args.seconds,'threads':args.threads,'seed':args.seed,'full_only':args.full,'prime_propagation':args.primes}
    print(report,flush=True)
    class Incumbent(cp_model.CpSolverSolutionCallback):
        def __init__(self):super().__init__();self.best=-1
        def on_solution_callback(self):
            es=[edge for edge,flag in arcs.items()if self.value(flag)];u=next(k for k,v in centers.items()if self.value(v));prefix=fixed+choices[u]
            assert not pole_table(prefix+es) and not cycle_sets(bulk+prefix+es)
            if len(es)<=self.best:return
            self.best=len(es);artifact={'hh_count':len(es),'hh_edges':es,'center':u,'seconds':self.wall_time};args.output.with_suffix('.incumbent.json').write_text(json.dumps(artifact)+'\n');print('incumbent',len(es),u,self.wall_time,flush=True)
            if len(es)==100:
                assert {a for a,b in choices[u]+es}==set(O)-{131}
                assert {b for a,b in choices[u]+es if b>=0}==set(I)-{143}
                (args.output.parent/'upper-candidate.json').write_text(json.dumps({'C':C,'source':143,'sink':131,'edges':prefix+es,'center':u})+'\n')
    callback=Incumbent();status=solver.solve(model,callback);report['solver_status']=solver.status_name(status);report['maximum_found']=callback.best;report['statistics']=solver.response_stats();args.output.write_text(json.dumps(report,indent=2)+'\n');print(report['solver_status'],flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--hint',type=Path);p.add_argument('--seconds',type=int,default=360);p.add_argument('--threads',type=int,default=3);p.add_argument('--seed',type=int,default=119);p.add_argument('--full',action='store_true');p.add_argument('--primes',action='store_true');p.add_argument('--output',type=Path,required=True);run(p.parse_args())
