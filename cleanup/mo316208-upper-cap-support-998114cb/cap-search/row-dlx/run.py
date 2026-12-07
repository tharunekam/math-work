"""Export frozen neutral rows, run Algorithm X, and replay any physical witness."""
import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import subprocess
import sys
from time import monotonic

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
import four_row_search as baseline

phys=baseline.phys
PINS={**baseline.pins.PINS,
      'cap-search/four_row_search.py':'91bac3de04abc5d43d524e323e64469d8f769f6cc155906cd97af8428a7a9644',
      'cap-search/tile_cap_search.py':'16220120da669aac8c9abb7ae5e45c95fe1fab8963d20d30c0cf3ad034b20575'}
DEFAULT_BINARY=HERE/'row_dlx'


def packet(path,C,s,z,core):
    pins={k:phys.digest(phys.ROOT/k) for k in PINS}
    if pins!=PINS:
        raise ValueError('archived source or mathematical input hash changed')
    comp,nc,starts,ends,outs,ins=phys.free_chains(C,s,z,core)
    tails,heads=sorted(outs),sorted(ins)
    n=len(tails)
    out_col={a:i for i,a in enumerate(tails)}
    in_col={b:n+i for i,b in enumerate(heads)}
    raw=[(a,b) for a in tails for b in heads if a!=b and comp[a]!=comp[b]
         and (a%2==b%2 or a%2==C%2)]
    arcs,rounds=phys.propagate(raw)
    rows=baseline.neutral_rows(arcs,comp,C)
    if nc!=n+5 or len({comp[a] for a in tails})!=n or len({comp[b] for b in heads})!=n:
        raise ValueError('contracted chain/slot degree mismatch')
    with path.open('w',encoding='ascii',newline='\n') as f:
        print(2*n+1,nc,len(rows),file=f)
        for pole,row in rows:
            columns=[out_col[a] for a,b in row]+[in_col[b] for a,b in row]
            if pole%2:
                columns.append(2*n)
            components=[v for a,b in row for v in (comp[a],comp[b])]
            print(len(columns),len(row),*columns,*components,file=f)
    catalog_hash=hashlib.sha256(json.dumps(rows,separators=(',',':')).encode()).hexdigest()
    metadata=dict(C=C,shift=s,sink=z,core_id=core,dependency_sha256=pins,
                  free_slots=n,chain_components=nc,physical_starts=starts,physical_ends=ends,
                  tail_labels=tails,head_labels=heads,tail_components=[comp[a] for a in tails],
                  head_components=[comp[b] for b in heads],raw_supported_arcs=len(arcs),
                  propagation_rounds=rounds,rows=len(rows),columns=2*n+1,problem_sha256=phys.digest(path),
                  rows_by_kind=dict(Counter(('odd' if pole%2 else 'even')+str(len(row)) for pole,row in rows)),
                  row_catalog_sha256=catalog_hash,real_edges=len({e for _,row in rows for e in row}))
    return metadata,rows


def check_solution(info,rows,ids):
    if len(ids)!=len(set(ids)) or not all(type(i) is int and 0<=i<len(rows) for i in ids):
        raise ValueError('invalid selected row IDs')
    chosen=[rows[i] for i in ids]
    selected=[e for _,row in chosen for e in row]
    if sum(S%2 for S,_ in chosen)!=1 or any(sum(Fraction(1,b-a) for a,b in row)
                                              for _,row in chosen):
        raise ValueError('selected row charge/quartet mismatch')
    if (Counter(a for a,b in selected)!=Counter(info['tail_labels'])
            or Counter(b for a,b in selected)!=Counter(info['head_labels'])):
        raise ValueError('selected rows do not cover both shores exactly')
    return selected


def run(args):
    base=args.out
    base.parent.mkdir(parents=True,exist_ok=True)
    info=dict(solver='Algorithm X with rollback forest',solver_incumbent=False,
              exact_upper_verified=False,cap_full_replay=False,formal_exclusion=False,
              full_problem_solved=False,build_only=args.build_only,seed=args.seed,
              seconds_requested=args.seconds,node_limit=args.nodes,source_sha256=phys.digest(__file__),
              cpp_sha256=phys.digest(HERE/'row_dlx.cpp'))
    if not (math.isfinite(args.seconds) and args.seconds>0 and
            0<=args.nodes<2**64 and 0<=args.seed<2**64):
        raise ValueError('invalid search budget/seed')
    start=monotonic()
    stage='export'
    try:
        problem=base.with_suffix('.dlx')
        meta,rows=packet(problem,args.C,args.s,args.z,args.core)
        info.update(meta,build_seconds=monotonic()-start)
        phys.write_json(base.with_suffix('.model.json'),info)
        if args.build_only:
            info['status']='BUILT'
        else:
            stage='solve'
            info['binary_sha256']=phys.digest(args.binary)
            proc=subprocess.run([str(args.binary.resolve()),str(problem),str(args.seconds),
                                 str(args.nodes),str(args.seed)],capture_output=True,text=True,check=True)
            result=json.loads(proc.stdout)
            status=result['status']
            if status not in ('FOUND','BUDGET','EXHAUSTED'):
                raise ValueError('unrecognized DLX status')
            info.update(status=status,search=result,solver_incumbent=status=='FOUND')
            if status=='FOUND':
                stage='independent_replay'
                selected=check_solution(meta,rows,result['row_ids'])
                info['selected_neutral_rows']=[rows[i] for i in result['row_ids']]
                phys.save_incumbent(info,base,selected)
    except Exception as ex:
        info.update(failure_stage=stage,error=type(ex).__name__+': '+str(ex))
    info['total_seconds']=monotonic()-start
    phys.write_json(base.with_suffix('.receipt.json'),info)
    return info


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for k in ('C','s','z'):
        p.add_argument(k,type=int)
    p.add_argument('--core',type=int,choices=range(6))
    p.add_argument('--seconds',type=float,default=120)
    p.add_argument('--nodes',type=int,default=0,help='maximum visited states; zero means no node limit')
    p.add_argument('--seed',type=int,default=0,help='zero preserves catalogue order')
    p.add_argument('--binary',type=Path,default=DEFAULT_BINARY)
    p.add_argument('--build-only',action='store_true')
    p.add_argument('--out',type=Path,required=True)
    receipt=run(p.parse_args())
    print(json.dumps({k:receipt.get(k) for k in ('status','rows_by_kind','search','failure_stage','error',
                                                  'exact_upper_verified','cap_full_replay')}))
    raise SystemExit(int('failure_stage' in receipt))
