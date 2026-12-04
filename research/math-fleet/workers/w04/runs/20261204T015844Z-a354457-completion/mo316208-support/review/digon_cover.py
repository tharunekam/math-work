"""Integral rational degree-cover construction with a pool of zero-cost digons."""
import argparse
import json
import sys
from collections import defaultdict
from pathlib import Path

folder=Path(__file__).resolve().parent
sys.path.insert(0,str(folder.parent/'search/solver-deps'))
from ortools.sat.python import cp_model
from reciprocal_obstruction import is_zero_function, source_data


def main():
    p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=60)
    p.add_argument('--source',type=int,default=156);p.add_argument('--sink',type=int,default=160)
    p.add_argument('--seed',type=int,default=85);p.add_argument('--soft',action='store_true')
    p.add_argument('--best',type=Path);args=p.parse_args()
    meta=json.loads((folder/'C181-field-cover.json').read_text());O=set(meta['out'])-{args.sink};I=set(meta['in'])-{args.source}
    rows=json.loads((folder/'repair-rows.json').read_text());model=cp_model.CpModel()
    out=defaultdict(list);inc=defaultdict(list);variables={}
    for i,tile in enumerate(rows):
        if not isinstance(tile,list) or any(a not in O or b not in I for a,b in tile):continue
        v=model.new_bool_var(f't{i}');variables[i]=v
        for a,b in tile:out[a].append(v);inc[b].append(v)
    pool={u:model.new_bool_var(f'pool{u}') for u in O&I};slack=[]
    for table,side in [(out,O),(inc,I)]:
        for u in side:
            terms=list(table[u]);
            if u in pool:terms.append(pool[u])
            if args.soft:
                bad=model.new_bool_var('uncovered');slack.append(bad);terms.append(bad)
            model.add_exactly_one(terms)
    pairs=model.new_int_var(0,len(pool)//2,'pairs');model.add(2*pairs==sum(pool.values()))
    if args.soft:model.minimize(1000*sum(slack)+pairs)
    if args.best and args.best.exists():
        old=json.loads(args.best.read_text());chosen=set(old['row_ids']);pooled=set(old['unpaired_pool'])
    else:chosen=set();pooled=set(pool)
    for i,v in variables.items():model.add_hint(v,int(i in chosen))
    for u,v in pool.items():model.add_hint(v,int(u in pooled))
    solver=cp_model.CpSolver();solver.parameters.max_time_in_seconds=args.seconds;solver.parameters.num_search_workers=1;solver.parameters.random_seed=args.seed
    output=folder/f'digon-{args.seed}.json'
    class Save(cp_model.CpSolverSolutionCallback):
        def on_solution_callback(self):
            selected=sorted(i for i,v in variables.items() if self.value(v));free=sorted(u for u,v in pool.items() if self.value(v));holes=sum(self.value(v) for v in slack)
            assert len(free)%2==0
            witness={'row_ids':selected,'unpaired_pool':free,'holes':holes,'source':args.source,'sink':args.sink}
            if not holes:
                fixed,_,_=source_data();S=lambda a:a+104 if a>=0 else a
                es=[(S(a),S(b)) for a,b in fixed]+[(4,-2),(7,5),(1,3)]
                for i in selected:es.extend(map(tuple,rows[i]))
                for a,b in zip(free[::2],free[1::2]):es.extend([(a,b),(b,a)])
                assert len(set(a for a,b in es))==len(set(b for a,b in es))==len(es)
                assert is_zero_function(es);witness['edges']=es
            output.write_text(json.dumps(witness)+'\n');print('holes',holes,'pairs',len(free)//2,'neutral tiles',len(selected),flush=True)
            if not holes:self.stop_search()
    callback=Save();st=solver.solve(model,callback);print('status',solver.status_name(st),solver.wall_time,flush=True)


if __name__=='__main__':main()
