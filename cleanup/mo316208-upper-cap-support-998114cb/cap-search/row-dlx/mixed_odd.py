"""Arbitrary collections of directed neutral odd quartets in the physical five-path model."""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
import hashlib
import json
import math
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from time import monotonic

import extended as prev

phys=prev.phys
PIN='4fc35e23d37a132219d0ebb1e2cdc3eb9eb7f77c027327643cc64ffd24697e63'
SCOPE=('Any collection of neutral four-edge rows at odd poles, with all physical directions allowed; '
       'arbitrary neutral even triples/quartets plus the four recorded radius-12 primitive 5/6 families. '
       'All selected rows must be slot-disjoint and their physical graph must be acyclic.')


def flux(C,row):
    return sum((1 if a%2==C%2 else -1) for a,b in row if a%2!=b%2)


def odd_rows(arcs,comp):
    poles=defaultdict(list)
    for a,b in arcs:
        if (a+b)%2:
            poles[a+b].append((a,b))
    output=[]
    for S,edges in sorted(poles.items()):
        edges.sort()
        lcm=math.lcm(*(abs(b-a) for a,b in edges))
        values=[lcm//(b-a) for a,b in edges]
        pairs=defaultdict(list)
        for i,j in combinations(range(len(edges)),2):
            if abs(values[i])!=abs(values[j]):
                pairs[values[i]+values[j]].append((i,j))
        for total,first in pairs.items():
            for i,j in first:
                for k,l in pairs.get(-total,()):
                    if j>=k or len({abs(values[t]) for t in (i,j,k,l)})!=4:
                        continue
                    row=tuple(edges[t] for t in (i,j,k,l))
                    if prev.native.baseline.compatible_with_chains(row,comp):
                        assert sum(Fraction(1,b-a) for a,b in row)==0
                        output.append((S,row))
    return sorted(output)


def packet(path,C,s,z,core):
    if phys.digest(prev.__file__)!=PIN:
        raise ValueError('pinned predecessor changed')
    with TemporaryDirectory(dir=path.parent) as work:
        meta,rows=prev.packet(Path(work)/'restricted.dlx',C,s,z,core)
    comp,nc,_,_,outs,ins=phys.free_chains(C,s,z,core)
    # Recompute support on the COMPLETE raw directed arc graph. In particular,
    # never apply forward-only odd-pole propagation to any mixed/reverse row.
    raw=[(a,b) for a in sorted(outs) for b in sorted(ins) if a!=b and comp[a]!=comp[b]]
    arcs,rounds=phys.propagate(raw)
    allodd=odd_rows(arcs,comp)
    count=Counter(flux(C,row) for _,row in allodd)
    if set(count)-{-4,0,4}:
        raise ValueError('unexpected odd-pole flux')
    oldodd={(S,tuple(sorted(row))) for S,row in rows if S%2}
    forward={(S,row) for S,row in allodd if flux(C,row)==4}
    if oldodd!=forward:
        raise ValueError('full-domain forward quartet count differs from pinned catalogue')
    additions=[(S,row) for S,row in allodd if flux(C,row)!=4]
    base_count=len(rows)
    rows.extend(additions)
    if len({tuple(sorted(row)) for _,row in rows})!=len(rows):
        raise ValueError('duplicate row')
    support=set(arcs)
    if any(e not in support for _,row in rows for e in row):
        raise ValueError('row absent in full directed propagated support')
    n=len(outs)
    tail_column={a:i for i,a in enumerate(meta['tail_labels'])}
    head_column={b:n+i for i,b in enumerate(meta['head_labels'])}
    degree_flux=sum(a%2==C%2 for a in outs)-sum(b%2==C%2 for b in ins)
    if degree_flux!=4:
        raise ValueError('inconsistent parity on terminal boundaries')
    with path.open('w',encoding='ascii',newline='\n') as f:
        print(2*n,nc,len(rows),file=f)
        for _,row in rows:
            columns=[tail_column[a] for a,b in row]+[head_column[b] for a,b in row]
            chain_edges=[v for a,b in row for v in (comp[a],comp[b])]
            print(len(columns),len(row),*columns,*chain_edges,file=f)
    meta.update(scope=SCOPE,predecessor_source_sha256=PIN,one_quartet_rows=base_count,
        one_quartet_catalog_sha256=meta['row_catalog_sha256'],one_quartet_problem_sha256=meta['problem_sha256'],
        one_quartet_only_supported_arcs=meta['raw_supported_arcs'],one_quartet_only_propagation_rounds=meta['propagation_rounds'],
        full_raw_arcs=len(raw),raw_supported_arcs=len(arcs),propagation_rounds=rounds,
        odd_row_counts_by_flux=dict(sorted(count.items())),odd_rows=len(allodd),
        new_mixed_or_reverse_rows=len(additions),degree_forced_flux=degree_flux,
        rows=len(rows),rows_by_kind=dict(Counter(('odd' if S%2 else 'even')+str(len(row)) for S,row in rows)),
        real_edges=len({e for _,row in rows for e in row}),columns=2*n,shared_quartet_column=False,
        row_catalog_sha256=hashlib.sha256(json.dumps(rows,separators=(',',':')).encode()).hexdigest(),
        problem_sha256=phys.digest(path))
    return meta,rows


def check_solution(meta,rows,ids):
    if len(set(ids))!=len(ids) or not all(type(i) is int and 0<=i<len(rows) for i in ids):
        raise ValueError('invalid row IDs')
    selected=[rows[i] for i in ids]
    edges=[e for _,row in selected for e in row]
    if (Counter(a for a,b in edges)!=Counter(meta['tail_labels']) or
            Counter(b for a,b in edges)!=Counter(meta['head_labels'])):
        raise ValueError('free slot coverage mismatch')
    for S,row in selected:
        if (not all(a+b==S for a,b in row) or len({abs(b-a) for a,b in row})!=len(row)
            or sum(Fraction(1,b-a) for a,b in row)!=0):
            raise ValueError('invalid midpoint row charge or span')
    odd=[row for S,row in selected if S%2]
    counts=Counter(flux(meta['C'],row) for row in odd)
    if any(len(row)!=4 for row in odd) or set(counts)-{-4,0,4} or sum(k*m for k,m in counts.items())!=4:
        raise ValueError('invalid selected odd quartet flux')
    return edges,dict(sorted(counts.items()))


def main(args):
    out=args.out;out.parent.mkdir(parents=True,exist_ok=True)
    if not(math.isfinite(args.seconds) and args.seconds>0 and 0<=args.nodes<2**64 and 0<=args.seed<2**64):
        raise ValueError('invalid solver parameters')
    start=monotonic()
    info=dict(solver='Unrestricted odd-quartet count / rollback DLX',scope=SCOPE,seed=args.seed,node_limit=args.nodes,
              seconds_requested=args.seconds,build_only=args.build_only,solver_incumbent=False,
              exact_upper_verified=False,cap_full_replay=False,formal_exclusion=False,full_problem_solved=False,
              source_sha256=phys.digest(__file__))
    stage='export'
    try:
        path=out.with_suffix('.dlx')
        meta,rows=packet(path,args.C,args.s,args.z,args.core)
        info.update(meta,build_seconds=monotonic()-start)
        phys.write_json(out.with_suffix('.model.json'),info)
        if args.build_only:
            info['status']='BUILT'
        else:
            stage='solve'
            info['binary_sha256']=phys.digest(args.binary)
            p=subprocess.run([str(args.binary.resolve()),str(path),str(args.seconds),str(args.nodes),str(args.seed)],
                             capture_output=True,text=True,check=True)
            result=json.loads(p.stdout)
            if result['status'] not in ('FOUND','BUDGET','EXHAUSTED'):
                raise ValueError('unknown native status')
            info.update(status=result['status'],search=result,solver_incumbent=result['status']=='FOUND')
            if info['solver_incumbent']:
                stage='independent_replay'
                chosen=result['row_ids']
                edges,counts=check_solution(info,rows,chosen)
                info.update(selected_neutral_rows=[rows[i] for i in chosen],selected_odd_rows_by_flux=counts,
                            selected_crossing_count=4*sum(counts.values()))
                phys.save_incumbent(info,out,edges)
    except Exception as ex:
        info.update(failure_stage=stage,error=type(ex).__name__+': '+str(ex))
    info['total_seconds']=monotonic()-start
    phys.write_json(out.with_suffix('.receipt.json'),info)
    return info


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for k in ('C','s','z'):
        p.add_argument(k,type=int)
    p.add_argument('--core',type=int,choices=range(6))
    p.add_argument('--seconds',type=float,default=120)
    p.add_argument('--nodes',type=int,default=0)
    p.add_argument('--seed',type=int,default=0)
    p.add_argument('--binary',type=Path,default=prev.native.DEFAULT_BINARY)
    p.add_argument('--build-only',action='store_true')
    p.add_argument('--out',type=Path,required=True)
    r=main(p.parse_args())
    print(json.dumps({k:r.get(k) for k in ('status','odd_row_counts_by_flux','rows','columns','search',
                                           'error','exact_upper_verified','cap_full_replay')}))
    raise SystemExit(int('failure_stage' in r))
