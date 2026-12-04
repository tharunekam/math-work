"""Construct an acyclic C181 upper cap via an exact-cover/vehicle-routing formulation."""
import argparse,json,sys,time
from collections import defaultdict
from pathlib import Path
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'solver-deps'))
from ortools.sat.python import cp_model
from wide_extension import input_data
from translated_sat import cycle_sets
from three_bridge import pole_table


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--tiles',required=True,type=Path);parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--seconds',type=int,default=180);parser.add_argument('--threads',type=int,default=3)
    parser.add_argument('--source',type=int);parser.add_argument('--sink',type=int);
    parser.add_argument('--seed',type=int,default=37);parser.add_argument('--shift',type=int,default=104)
    args=parser.parse_args(); C,frozen,bulk,original_O,original_I=input_data(args.shift)
    bridge=[(4,-2),(7,5),(1,3)];fixed=bulk+frozen+bridge;assert not cycle_sets(fixed)
    # Every fixed component is a simple directed path. Its high outgoing/incoming ports,
    # if present, can occur only at the respective path endpoints.
    parent={}
    def find(u):
        if u not in parent:return u
        parent[u]=find(parent[u]);return parent[u]
    for a,b in fixed:
        x,y=find(a),find(b);assert x!=y;parent[x]=y
    O=sorted(set(original_O)-{a for a,b in bridge});I=sorted(set(original_I)-{b for a,b in bridge});
    sides={find(v) for v in O+I}; index={v:i+1 for i,v in enumerate(sorted(sides))}
    out_comp={v:index[find(v)] for v in O};in_comp={v:index[find(v)] for v in I}
    assert len(set(out_comp.values()))==len(O) and len(set(in_comp.values()))==len(I)
    model=cp_model.CpModel();rows=[];by_edge=defaultdict(list);by_slot=defaultdict(list)
    for raw in json.loads(args.tiles.read_text()):
        tile=[tuple(e)for e in raw]
        if any(a not in out_comp or b not in in_comp or out_comp[a]==in_comp[b] for a,b in tile):continue
        flag=model.new_bool_var(f't{len(rows)}');rows.append((flag,tile))
        for a,b in tile:by_edge[a,b].append(flag);by_slot[a,0].append(flag);by_slot[b,1].append(flag)
    sources={v:model.new_bool_var(f's{v}') for v in I};sinks={v:model.new_bool_var(f'z{v}') for v in O}
    model.add_exactly_one(sources.values());model.add_exactly_one(sinks.values())
    for v in set(O)&set(I):model.add_at_most_one(sources[v],sinks[v])
    for a in O:model.add_exactly_one(by_slot[a,0]+[sinks[a]])
    for b in I:model.add_exactly_one(by_slot[b,1]+[sources[b]])
    # True for the fixed u=4,k=1 assignment regardless of whether odd-jump four-tiles appear.
    model.add(sum(q for v,q in sources.items() if v%2)==sum(q for v,q in sinks.items() if v%2))
    if args.source is not None:model.add(sources[args.source]==1)
    if args.sink is not None:model.add(sinks[args.sink]==1)
    if all(len(t)==3 for _,t in rows):
        # A selected neutral triple at midpoint sum S uses total label sum 3S.
        # All free labels sum to 11836 in this fixed C181 model.
        required=(sum(O)+sum(I))%3
        for r in range(3):
            model.add(sum(v for u,v in sources.items() if u%3==r)==sum(v for u,v in sinks.items() if u%3==(required-r)%3))
    arcs=[];always=model.new_constant(1)
    for (a,b),flags in by_edge.items():
        flag=flags[0]
        if len(flags)>1:
            flag=model.new_bool_var(f'e{a}_{b}');model.add(sum(flags)==flag)
        arcs.append((out_comp[a],in_comp[b],flag))
    arcs.extend((0,in_comp[b],v) for b,v in sources.items());arcs.extend((out_comp[a],0,v) for a,v in sinks.items())
    all_comps=set(index.values());arcs.extend((0,k,always) for k in all_comps-set(in_comp.values()));arcs.extend((k,0,always) for k in all_comps-set(out_comp.values()))
    model.add_multiple_circuit(arcs)
    valid=model.validate();assert not valid,valid
    solver=cp_model.CpSolver();solver.parameters.max_time_in_seconds=args.seconds;solver.parameters.num_search_workers=args.threads;solver.parameters.random_seed=args.seed
    print(json.dumps({'C':C,'tiles':len(rows),'components':len(sides),'arcs':len(arcs),'seconds':args.seconds,'threads':args.threads}),flush=True)
    status=solver.solve(model);label=solver.status_name(status);out={'C':C,'u':4,'k':1,'tiles':args.tiles.name,'seed':args.seed,'forced_source':args.source,'forced_sink':args.sink,'status':label,'statistics':solver.response_stats()}
    if status in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        cap=frozen+bridge+[e for flag,tile in rows if solver.boolean_value(flag) for e in tile];st=next(b for b,v in sources.items()if solver.boolean_value(v));sk=next(a for a,v in sinks.items()if solver.boolean_value(v));assert not cycle_sets(bulk+cap) and not pole_table(cap)
        out['candidate']={'C':C,'source':st,'sink':sk,'edges':cap};(args.output.parent/'upper-candidate.json').write_text(json.dumps(out['candidate'])+'\n')
    args.output.write_text(json.dumps(out,indent=2)+'\n');print(label,flush=True)

if __name__=='__main__':main()
