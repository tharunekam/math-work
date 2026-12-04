"""Add the radius-12 primitive five/six-edge shapes to the frozen 3/4-row DLX catalogue."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import argparse
import hashlib
import json
import math
import subprocess

import run as native

HERE=Path(__file__).resolve().parent
phys=native.phys
SHAPE_RECEIPT='triage-upper/primitive-tile-receipt.json'
ADDED_PINS={
    SHAPE_RECEIPT:'8898ba61302f50b04c272ed302d43b35ac72686c09e7ffef5c4e917dcc15f2ab',
    'triage-upper/primitive-tile-review.py':'bb9af39a4bd4e6915578f0bbbcd089a64d4bf9e2a43f37b0eea28636a18dd682',
    'cap-search/row-dlx/run.py':'a228ef26ceec75b55966d12af38adbb5391154e7591a5466b54c184371f34e5c',
    'cap-search/row-dlx/row_dlx.cpp':'aba882ed201aa463a8821c0e47d775a4fac5296452714171513cc28363ecaa4a'}
SCOPE=('One arbitrary forward odd neutral quartet. Integer midpoints may use any admitted neutral '
       '3/4-arc row, or a signed integral dilation/translation of one of four recorded primitive '
       'radius-12 five/six-arc rows. Unions at one midpoint are permitted.')


def shapes():
    data=json.loads((phys.ROOT/SHAPE_RECEIPT).read_bytes())
    out=[tuple(r['row']) for r in data['catalog'] if r['dilation_gcd']==1
         and r['proper_signed_zero_subrow'] is None and r['radius']==12 and r['length'] in (5,6)]
    assert len(set(out))==len(out)==4 and sorted(map(len,out))==[5,5,5,6]
    for row in out:
        assert gcd(*row)==1 and len(set(map(abs,row)))==len(row)
        assert sum(Fraction(1,j) for j in row)==0
        assert all(sum(Fraction(1,j) for j in part)!=0 for n in range(1,len(row))
                   for part in combinations(row,n))
    return out


def new_rows(meta,shape_list):
    tails,heads=meta['tail_labels'],meta['head_labels']
    outs,ins=set(tails),set(heads)
    comp=dict(zip(tails,meta['tail_components']))
    for b,v in zip(heads,meta['head_components']):
        if b in comp and comp[b]!=v:
            raise ValueError('inconsistent shared offset component')
        comp[b]=v
    accepted=[]
    for family,shape in enumerate(shape_list):
        # The smallest absolute halfspan, with the sign in the archive, uniquely
        # anchors every translated and oriented dilation of this primitive shape.
        k0=shape[0]
        for a in tails:
            for b in heads:
                if a==b or (b-a)%(2*k0):
                    continue
                scale=(b-a)//(2*k0)
                p=(a+b)//2
                row=tuple(sorted((p-scale*j,p+scale*j) for j in shape))
                if not all(t in outs and h in ins and comp[t]!=comp[h] for t,h in row):
                    continue
                if not native.baseline.compatible_with_chains(row,comp):
                    continue
                assert all(t+h==2*p for t,h in row) and sum(Fraction(1,h-t) for t,h in row)==0
                accepted.append((family,p,scale,row))
    accepted.sort()
    if len({row for _,_,_,row in accepted})!=len(accepted):
        raise ValueError('ambiguous primitive shape/center/scale')
    return accepted


def packet(path,C,s,z,core):
    pins={k:phys.digest(phys.ROOT/k) for k in ADDED_PINS}
    if pins!=ADDED_PINS:
        raise ValueError('extended source/census hash mismatch')
    with TemporaryDirectory(dir=path.parent) as work:
        old=Path(work)/'base.dlx'
        meta,rows=native.packet(old,C,s,z,core)
        base_count=len(rows)
        shape_list=shapes()
        extra=new_rows(meta,shape_list)
        n=meta['free_slots']
        oc={a:i for i,a in enumerate(meta['tail_labels'])}
        ic={b:i for i,b in enumerate(meta['head_labels'])}
        with old.open('rb') as base,path.open('wb') as dest:
            base.readline()
            dest.write(f"{2*n+1} {meta['chain_components']} {len(rows)+len(extra)}\n".encode())
            dest.writelines(base)
            for _,p,_,row in extra:
                tails=[oc[a] for a,b in row]
                heads=[ic[b] for a,b in row]
                cols=tails+[n+j for j in heads]
                comp=[v for i,j in zip(tails,heads) for v in
                      (meta['tail_components'][i],meta['head_components'][j])]
                record=[len(cols),len(row),*cols,*comp]
                dest.write((' '.join(map(str,record))+'\n').encode())
                rows.append((2*p,row))
    keys={tuple(sorted(row)) for _,row in rows}
    if len(keys)!=len(rows):
        raise ValueError('duplicate directed row in combined catalogue')
    family_meta=[]
    pos=base_count
    for k,shape in enumerate(shape_list):
        family=[(p,scale) for f,p,scale,_ in extra if f==k]
        family_meta.append(dict(signed_halfspans=shape,count=len(family),row_id_start=pos,
            row_id_end_exclusive=pos+len(family),scale_counts=dict(sorted(Counter(t for _,t in family).items()))))
        pos+=len(family)
    meta.update(base_rows=base_count,base_row_catalog_sha256=meta['row_catalog_sha256'],
        base_problem_sha256=meta['problem_sha256'],base_real_edges=meta['real_edges'],
        added_dependencies_sha256=pins,extra_families=family_meta,extra_rows=len(extra),
        scope=SCOPE,rows=len(rows),rows_by_kind=dict(Counter(
          ('odd' if S%2 else 'even')+str(len(row)) for S,row in rows)),
        row_catalog_sha256=hashlib.sha256(json.dumps(rows,separators=(',',':')).encode()).hexdigest(),
        real_edges=len({edge for _,row in rows for edge in row}),problem_sha256=phys.digest(path))
    return meta,rows


def main(args):
    out=args.out
    out.parent.mkdir(parents=True,exist_ok=True)
    start=monotonic()
    if not(math.isfinite(args.seconds) and args.seconds>0 and 0<=args.nodes<2**64 and 0<=args.seed<2**64):
        raise ValueError('invalid budget/seed')
    info=dict(solver='Extended neutral rows / Algorithm X with rollback forest',scope=SCOPE,
         seed=args.seed,node_limit=args.nodes,seconds_requested=args.seconds,build_only=args.build_only,
         solver_incumbent=False,exact_upper_verified=False,cap_full_replay=False,formal_exclusion=False,
         full_problem_solved=False,source_sha256=phys.digest(__file__))
    stage='export'
    try:
        problem=out.with_suffix('.dlx')
        meta,rows=packet(problem,args.C,args.s,args.z,args.core)
        info.update(meta,build_seconds=monotonic()-start)
        phys.write_json(out.with_suffix('.model.json'),info)
        if args.build_only:
            info['status']='BUILT'
        else:
            stage='solve'
            info['binary_sha256']=phys.digest(args.binary)
            r=subprocess.run([str(args.binary.resolve()),str(problem),str(args.seconds),str(args.nodes),
                              str(args.seed)],capture_output=True,text=True,check=True)
            result=json.loads(r.stdout)
            if result['status'] not in ('FOUND','BUDGET','EXHAUSTED'):
                raise ValueError('unknown solve status')
            info.update(status=result['status'],search=result,solver_incumbent=result['status']=='FOUND')
            if info['solver_incumbent']:
                stage='independent_replay'
                ids=result['row_ids']
                edges=native.check_solution(info,rows,ids)
                info['selected_neutral_rows']=[rows[i] for i in ids]
                phys.save_incumbent(info,out,edges)
    except Exception as ex:
        info.update(failure_stage=stage,error=type(ex).__name__+': '+str(ex))
    info['total_seconds']=monotonic()-start
    phys.write_json(out.with_suffix('.receipt.json'),info)
    return info


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    for key in ('C','s','z'):
        parser.add_argument(key,type=int)
    parser.add_argument('--core',type=int,choices=range(6))
    parser.add_argument('--seconds',type=float,default=120)
    parser.add_argument('--nodes',type=int,default=0)
    parser.add_argument('--seed',type=int,default=0)
    parser.add_argument('--binary',type=Path,default=native.DEFAULT_BINARY)
    parser.add_argument('--out',type=Path,required=True)
    parser.add_argument('--build-only',action='store_true')
    info=main(parser.parse_args())
    print(json.dumps({k:info.get(k) for k in ('status','base_rows','extra_rows','rows_by_kind','search',
                      'error','exact_upper_verified','cap_full_replay')}))
    raise SystemExit(int('failure_stage' in info))
