"""Exact local exchanges of a partial digon-admitting degree cover."""
import argparse
import json
import random
import sys
import time
from collections import Counter,defaultdict
from pathlib import Path

folder=Path(__file__).resolve().parent
sys.path.insert(0,str(folder.parent/'search/solver-deps'))
from ortools.sat.python import cp_model
from reciprocal_obstruction import is_zero_function,source_data


def main():
    p=argparse.ArgumentParser();p.add_argument('--start',required=True,type=Path);p.add_argument('--seed',type=int,default=94);p.add_argument('--seconds',type=int,default=120);args=p.parse_args()
    rng=random.Random(args.seed);meta=json.loads((folder/'C181-field-cover.json').read_text());source,sink=156,160
    O=set(meta['out'])-{sink};I=set(meta['in'])-{source};rows=json.loads((folder/'repair-rows.json').read_text());base=json.loads(args.start.read_text())['row_ids'];start=time.monotonic();outputs=folder/f'lns-{args.seed}.json';counter=Counter()
    masks={j:(sum(1<<a for a,b in t),sum(1<<b for a,b in t)) for j,t in enumerate(rows) if isinstance(t,list) and all(a in O and b in I for a,b in t)}
    def residual(chosen):
        usedO={a for i in chosen for a,b in rows[i]};usedI={b for i in chosen for a,b in rows[i]};left=O-usedO;right=I-usedI;return left,right
    def quality(chosen):
        L,R=residual(chosen);return len(L^R)+2*(len(L&R)%2)
    def emit(chosen):
        L,R=residual(chosen);pool=sorted(L&R)
        if len(pool)%2:pool.pop()
        ds={'row_ids':chosen,'unpaired_pool':pool,'uncovered_out':sorted(L-set(pool)),'uncovered_in':sorted(R-set(pool)),'source':source,'sink':sink,'holes':quality(chosen)}
        if quality(chosen)==0:
            fixed,_,_=source_data();S=lambda a:a+104 if a>=0 else a;es=[(S(a),S(b)) for a,b in fixed]+[(4,-2),(7,5),(1,3)]
            es += [tuple(e) for i in chosen for e in rows[i]]
            for a,b in zip(pool[::2],pool[1::2]):es.extend([(a,b),(b,a)])
            assert len({a for a,b in es})==len({b for a,b in es})==len(es) and is_zero_function(es);ds['edges']=es
        outputs.write_text(json.dumps(ds)+'\n');print('holes',quality(chosen),'uncovered',ds['uncovered_out'],ds['uncovered_in'],'tiles',len(chosen),'stats',dict(counter),flush=True)
    best=quality(base);elite=[base];emit(base)
    while best and time.monotonic()-start<args.seconds:
        initial=rng.choice(elite);frac=rng.uniform(.30,.90);fixed=[i for i in initial if rng.random()<frac]
        L,R=residual(fixed);a0=sum(1<<v for v in O-L);b0=sum(1<<v for v in I-R)
        available=[i for i,(a,b) in masks.items() if not(a&a0 or b&b0)]
        model=cp_model.CpModel();out=defaultdict(list);inc=defaultdict(list);vars={};known=set(initial)
        for i in available:
            v=model.new_bool_var('');vars[i]=v;model.add_hint(v,int(i in known))
            for a,b in rows[i]:out[a].append(v);inc[b].append(v)
        LL,RR=residual(initial);pool={u:model.new_bool_var('') for u in L&R};slack=[]
        for u,v in pool.items():model.add_hint(v,int(u in LL&RR))
        for table,side in [(out,L),(inc,R)]:
            for u in side:
                bad=model.new_bool_var('');slack.append(bad);opts=table[u]+[bad]
                if u in pool:opts.append(pool[u])
                model.add_exactly_one(opts)
        model.add(2*model.new_int_var(0,len(pool)//2,'')==sum(pool.values()))
        cutoff=best-2 if rng.random()<.8 else best
        model.add(sum(slack)<=cutoff)
        solver=cp_model.CpSolver();solver.parameters.max_time_in_seconds=.9 if len(available)<1200 else 2.8;solver.parameters.num_search_workers=1;solver.parameters.random_seed=rng.randrange(2**30)
        status=solver.solve(model);counter[solver.status_name(status)]+=1
        if status in (cp_model.FEASIBLE,cp_model.OPTIMAL):
            chosen=sorted(fixed+[i for i,v in vars.items() if solver.value(v)]);q=quality(chosen)
            if q<best:best=q;elite=[chosen];emit(chosen)
            elif q==best and chosen not in elite:
                if len(elite)>20:del elite[1]
                elite.append(chosen)
    print(dict(counter),flush=True)

if __name__=='__main__':main()
