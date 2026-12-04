"""Reroute frozen neutral groups with arbitrary-arity arcs and a digon pool."""
import argparse
import json
import random
import sys
import time
from collections import Counter,defaultdict
from pathlib import Path

folder=Path(__file__).resolve().parent;sys.path.insert(0,str(folder.parent/'search'))
from direct_cap import add_neutrality,cp_model,midpoint_candidates,restrict_group
from reciprocal_obstruction import is_zero_function,source_data
from reconstruct_general import residues


def main():
    parser=argparse.ArgumentParser();parser.add_argument('--seconds',type=int,default=180);parser.add_argument('--seed',type=int,default=181);args=parser.parse_args();rng=random.Random(args.seed)
    meta=json.loads((folder/'C181-field-cover.json').read_text());allO=set(meta['out']);allI=set(meta['in']);rows=json.loads((folder/'repair-rows.json').read_text());old=json.loads((folder/'lns-94.json').read_text())
    initial=[tuple(map(tuple,rows[i])) for i in old['row_ids']];best=old['holes'];elite=[initial];counts=Counter();start=time.monotonic();output=folder/f'arc-digon-{args.seed}.json'
    while best and time.monotonic()-start<args.seconds:
        inc=rng.choice(elite);frac=rng.uniform(.35,.86);frozen=[es for es in inc if rng.random()<frac];fixed=[e for group in frozen for e in group];of={a for a,b in fixed};inf={b for a,b in fixed};O=allO-of;I=allI-inf
        model=cp_model.CpModel();by_out=defaultdict(list);by_in=defaultdict(list);arcs={}
        groups,_=midpoint_candidates(O,I)
        for loc,raw in groups.items():
            weights,scale=restrict_group(raw);terms=[]
            for (a,b),weight in weights.items():
                v=model.new_bool_var('');terms.append((v,weight));arcs[a,b]=v;by_out[a].append(v);by_in[b].append(v)
                if (b,a) in arcs:model.add_at_most_one(arcs[b,a],v)
            if terms:add_neutrality(model,terms,scale)
        pool={v:model.new_bool_var('') for v in O&I};source={u:model.new_bool_var('') for u in I};sink={u:model.new_bool_var('') for u in O};model.add_exactly_one(source.values());model.add_exactly_one(sink.values());slack=[]
        for table,side,ends in ((by_in,I,source),(by_out,O,sink)):
            for u in side:
                z=model.new_bool_var('');slack.append(z);options=table[u]+[ends[u],z]
                if u in pool:options.append(pool[u]);model.add_at_most_one(source[u],sink[u])
                model.add_exactly_one(options)
        model.add(2*model.new_int_var(0,len(pool)//2,'')==sum(pool.values()));model.add(sum(slack)<=best-2)
        solver=cp_model.CpSolver();solver.parameters.num_search_workers=1;solver.parameters.random_seed=rng.randrange(1<<28);solver.parameters.max_time_in_seconds=2 if len(arcs)<1200 else 4
        st=solver.solve(model);counts[solver.status_name(st)]+=1
        if st in (cp_model.FEASIBLE,cp_model.OPTIMAL):
            hh=fixed+[e for e,v in arcs.items() if solver.value(v)];assert not residues(hh)
            pool_list=sorted(u for u,v in pool.items() if solver.value(v));s=next(u for u,v in source.items() if solver.value(v));t=next(u for u,v in sink.items() if solver.value(v));assert len(pool_list)%2==0 and s!=t
            oo=sorted(allO-{a for a,b in hh}-set(pool_list)-{t});ii=sorted(allI-{b for a,b in hh}-set(pool_list)-{s});new=len(oo)+len(ii);assert new<best;best=new
            record={'holes':new,'source':s,'sink':t,'uncovered_out':oo,'uncovered_in':ii,'hh_nondigon':hh,'digon_vertices':pool_list}
            if not best:
                seed,_,_=source_data();shift=lambda a:a+104 if a>=0 else a
                all_edges=[(shift(a),shift(b)) for a,b in seed]+[(4,-2),(7,5),(1,3)]+hh
                for a,b in zip(pool_list[::2],pool_list[1::2]):all_edges+= [(a,b),(b,a)]
                assert is_zero_function(all_edges) and len({a for a,b in all_edges})==len(all_edges)==len({b for a,b in all_edges});record['edges']=all_edges
            output.write_text(json.dumps(record)+'\n');print('incumbent',best,'pool',len(pool_list),'stats',dict(counts),flush=True)
            by_mid=defaultdict(list)
            for a,b in hh:by_mid[a+b].append((a,b))
            elite=[list(by_mid.values())]
    print('best',best,dict(counts),flush=True)


if __name__=='__main__':main()
