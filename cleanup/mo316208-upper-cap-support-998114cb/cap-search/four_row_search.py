"""Physical five-path search with one odd quartet and arbitrary neutral rows of 3 or 4 HH arcs."""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from time import monotonic
import hashlib, json, math
import any_circuit_search as phys
import restricted_cap_search as pins
from tile_cap_search import compatible_with_chains


def neutral_rows(arcs, comp, C):
    by_pole=defaultdict(list)
    for a,b in arcs:
        if (a+b)%2==0 or a%2==C%2:
            by_pole[a+b].append((a,b))
    result=[]
    for S,es in sorted(by_pole.items()):
        es=sorted(es)
        L=math.lcm(*(abs(b-a) for a,b in es))
        val=[L//(b-a) for a,b in es]
        by_value={v:i for i,v in enumerate(val)}
        assert len(by_value)==len(es)
        pairs=defaultdict(list)
        for i,j in combinations(range(len(es)),2):
            if abs(val[i])!=abs(val[j]): pairs[val[i]+val[j]].append((i,j))
        def keep(ix):
            row=tuple(es[i] for i in ix)
            if len({abs(val[i]) for i in ix})!=len(ix): return
            if not compatible_with_chains(row,comp): return
            assert sum(val[i] for i in ix)==0
            result.append((S,row))
        for w,ps in pairs.items():
            if S%2==0 and -w in by_value:
                k=by_value[-w]
                for i,j in ps:
                    if j<k: keep((i,j,k))
            for i,j in ps:
                for k,l in pairs.get(-w,()):
                    if j<k: keep((i,j,k,l))
    return result


def run(C,s,z,core,seconds,workers,seed,out,build_only=False):
    out=Path(out);out.parent.mkdir(parents=True,exist_ok=True)
    tm=monotonic();info=dict(C=C,shift=s,sink=z,core_id=core,seconds_requested=seconds,workers=workers,seed=seed,
       solver='CP-SAT neutral triple/quadruple row cover',scope='one arbitrary forward odd neutral quartet; any disjoint union of neutral 3/4-arc rows at integer midpoints',
       build_only=build_only,source_sha256=phys.digest(__file__),ortools_version=phys.ORTOOLS_VERSION,solver_incumbent=False,exact_upper_verified=False,cap_full_replay=False,formal_exclusion=False,full_problem_solved=False)
    stage='build'
    try:
        assert math.isfinite(seconds) and seconds>0 and workers>=1 and seed>=0
        deps=dict(pins.PINS);deps['cap-search/tile_cap_search.py']='16220120da669aac8c9abb7ae5e45c95fe1fab8963d20d30c0cf3ad034b20575'
        info['dependency_sha256']={k:phys.digest(phys.ROOT/k) for k in deps};assert info['dependency_sha256']==deps
        cp,info['engine_sha256']=phys.load_engine()
        comp,nc,starts,ends,os,ins=phys.free_chains(C,s,z,core)
        arcs=[(a,b) for a in sorted(os) for b in sorted(ins) if a!=b and comp[a]!=comp[b] and (a%2==b%2 or a%2==C%2)]
        arcs,it=phys.propagate(arcs);rows=neutral_rows(arcs,comp,C)
        info.update(raw_supported_arcs=len(arcs),propagation_rounds=it,chain_components=nc,
          rows_by_kind=dict(Counter(('odd' if S%2 else 'even')+str(len(row)) for S,row in rows)),
          row_catalog_sha256=hashlib.sha256(json.dumps(rows,separators=(',',':')).encode()).hexdigest())
        model=cp.CpModel();ys=[model.new_bool_var(f'row_{i}') for i in range(len(rows))]
        incidence=defaultdict(list);odd=[]
        for i,(S,row) in enumerate(rows):
            if S%2: odd.append(ys[i])
            for e in row: incidence[e].append(ys[i])
        model.add(sum(odd)==1)
        real={};cir=[];tpaths=defaultdict(list);hpaths=defaultdict(list)
        for a,b in sorted(incidence):
            lit=model.new_bool_var(f'edge_{a}_{b}');real[a,b]=lit
            model.add(lit==sum(incidence[a,b]));cir.append((comp[a],comp[b],lit))
            tpaths[a].append(lit);hpaths[b].append(lit)
        for a in sorted(os):model.add(sum(tpaths[a])==1)
        for b in sorted(ins):model.add(sum(hpaths[b])==1)
        virtual={}
        for j,e in enumerate(ends):
            for k,h in enumerate(starts):
                if e!=h:
                    v=model.new_bool_var(f'closure_{j}_{k}');virtual[j,k]=v;cir.append((e,h,v))
        present={i for a,b,_ in cir for i in (a,b)}
        missing=set(range(nc))-present
        if missing:
            off=model.new_bool_var('off');model.add(off==0)
            for i in sorted(missing):cir.append((i,(i+1)%nc,off))
        model.add_circuit(cir);assert not model.validate(),model.validate()
        info.update(model_validated=True,free_slots=len(os),rows=len(rows),real_edges=len(real),variables=len(model.proto.variables),constraints=len(model.proto.constraints),model_proto_sha256=pins.proto_digest(model,out.parent),build_seconds=monotonic()-tm)
        phys.write_json(out.with_suffix('.model.json'),info)
        if build_only:info['status']='BUILT'
        else:
            stage='solve';sol=cp.CpSolver();sol.parameters.max_time_in_seconds=seconds;sol.parameters.num_search_workers=workers;sol.parameters.random_seed=seed;sol.parameters.stop_after_first_solution=True
            st=sol.solve(model);info.update(status=sol.status_name(st),solver_seconds=sol.wall_time,num_branches=sol.num_branches,num_conflicts=sol.num_conflicts,solver_response=sol.response_stats(),solver_incumbent=st in (cp.FEASIBLE,cp.OPTIMAL));assert st!=cp.MODEL_INVALID
            if info['solver_incumbent']:
                stage='independent_replay';selected=[e for e,v in real.items() if sol.value(v)];chosen=[r for r,v in zip(rows,ys) if sol.value(v)];covered=Counter(e for _,row in chosen for e in row)
                assert covered==Counter(selected) and sum(S%2 for S,_ in chosen)==1
                assert all(sum(Fraction(1,b-a) for a,b in row)==0 for S,row in chosen)
                info['selected_neutral_rows']=chosen;phys.save_incumbent(info,out,selected)
    except Exception as ex:info.update(failure_stage=stage,error=type(ex).__name__+': '+str(ex))
    info['total_seconds']=monotonic()-tm;phys.write_json(out.with_suffix('.receipt.json'),info)
    print(json.dumps({k:info.get(k) for k in ('status','rows_by_kind','build_seconds','solver_seconds','failure_stage','error','exact_upper_verified','cap_full_replay')}),flush=True)
    return info

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for k in ('C','s','z'):p.add_argument(k,type=int)
    p.add_argument('--core',type=int,choices=range(6));p.add_argument('--seconds',type=float,default=120);p.add_argument('--workers',type=int,default=4);p.add_argument('--seed',type=int,default=0);p.add_argument('--out',type=Path,required=True);p.add_argument('--build-only',action='store_true')
    r=run(**vars(p.parse_args()));raise SystemExit(int('failure_stage' in r))
