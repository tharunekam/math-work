"""Verify every recorded rectangle and deconflict its normalized affine-square shape."""
import argparse
import hashlib
import json
import math
from collections import Counter
from fractions import Fraction as F
from pathlib import Path

from catalog_external_seeds import normalize,sqrt_fraction
from known_affine_grids import registry
from transpose_search import rational_square


def prior_height(rows,cols):
    end=sqrt_fraction(max(rows)+max(cols))
    star=[sqrt_fraction(r+max(cols)) for r in rows if r!=max(rows)]
    star += [sqrt_fraction(max(rows)+c) for c in cols if c!=max(cols)]
    return max((end/v).numerator for v in star)


def least_gap(rows,cols):
    roots=[sqrt_fraction(r+c) for c in cols for r in rows]
    den=math.lcm(*(r.denominator for r in roots))
    common=math.gcd(*(int(den*r) for r in roots))
    factor=F(den,common)**2
    d=min(min(b-a for a,b in zip(xs,xs[1:])) for xs in (sorted(rows),sorted(cols)))*factor
    assert d.denominator==1
    return int(d)


def certificate(rows,cols):
    rs=[sqrt_fraction(r+c) for c in cols for r in rows]
    den=math.lcm(*(z.denominator for z in rs))
    # Relative row and column gaps become integer after scaling by the square.
    rr=[int((r-min(rows))*den**2) for r in sorted(rows)]
    cc=[int((c+min(rows))*den**2) for c in sorted(cols)]
    zs=[[math.isqrt(r+c) for c in cc] for r in rr]
    assert len(set(rr))==len(set(cc))==5 and min(rr+cc)>=0
    assert all(x*x==r+c for r,zz in zip(rr,zs,strict=True) for x,c in zip(zz,cc,strict=True))
    return dict(rows=rr,columns=cc,roots=zs)


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--raw',type=Path,required=True)
    cli.add_argument('--plan',type=Path,required=True)
    cli.add_argument('--q',type=int,required=True)
    cli.add_argument('--known',type=Path,nargs='+',required=True)
    cli.add_argument('--elapsed',type=float,required=True)
    cli.add_argument('--new-seeds',type=Path,required=True)
    cli.add_argument('--receipt',type=Path,required=True)
    opts=cli.parse_args()
    reg=registry()
    for f in opts.known:
        for i,(marks,roots,source) in enumerate(json.loads(f.read_bytes())):
            reg.add(tuple(sorted(roots)),[F(y)**2-roots[0]**2 for y in marks],dict(input=f.name,index=i),1)
    before=len(reg.grids)
    plan=[tuple(map(int,s.split())) for s in opts.plan.read_text().splitlines()]
    done=[]; records=[]; totals=Counter(); fresh=[]; witnesses=[]; per_core=Counter()
    for line in opts.raw.read_text().splitlines():
        kind,*fields=line.split()
        core=tuple(map(int,fields[:4]));a,b,c,d=core
        assert a*a+d*d==b*b+c*c and a<b<c<d and math.gcd(*core)==1
        if kind=='core':
            nr,nc,s,e,mixed,old=map(int,fields[4:])
            assert mixed==per_core[core] and core==plan[len(done)]
            done.append(core);totals.update(row_labels=nr,column_labels=nc,residue_survivors=s,edges=e,
                                          mixed_rectangles=mixed,all_integral_rectangles_skipped=old)
            continue
        reverse=int(fields[4]); extras=list(map(F,fields[5:]))
        rr={F(0),F(c*c-a*a)};cc={F(a*a),F(b*b)}
        if reverse:rr,cc=cc,rr
        for x in extras[:3]:
            root=sqrt_fraction(x+min(cc))
            assert root.denominator<=opts.q and x not in rr
        for x in extras[3:]:
            root=sqrt_fraction(x+min(rr))
            assert root.denominator<=opts.q and x not in cc
        assert any(x.denominator>1 for x in extras)
        rr.update(extras[:3]);cc.update(extras[3:])
        assert (len(rr),len(cc))==(5,5 if kind=='witness' else 4)
        assert all(rational_square(x+y) for x in rr for y in cc)
        if kind=='witness':
            proof=certificate(rr,cc);witnesses.append(proof);print('FIVE',json.dumps(proof),flush=True);continue
        assert kind=='rectangle';per_core[core]+=1
        H=prior_height(rr,cc);gap=least_gap(rr,cc)
        row=normalize(rr,sorted(cc),dict(source='New asymmetric rational two-by-two core search',
                      cell_roots=core,transposed=bool(reverse),denominator_limit=opts.q,
                      prior_normalized_height=H,minimum_primitive_gap=gap))
        marks,roots,meta=row
        idx=reg.add(tuple(roots),[F(z)**2-roots[0]**2 for z in marks],{},3)
        if idx>=before and idx==before+len(fresh):fresh.append(row)
        records.append([list(core),reverse,[str(v) for v in extras],idx,H,gap])
    assert done==plan or witnesses
    witnesses+=reg.witnesses
    opts.new_seeds.write_text(json.dumps(fresh,indent=2)+'\n')
    out=dict(core_plan_sha256=hashlib.sha256(opts.plan.read_bytes()).hexdigest(),total_cores=len(plan),
             completed=len(done),denominator_limit=opts.q,elapsed_seconds=opts.elapsed,
             totals=dict(totals),baseline_shapes=before,additional_shapes=len(fresh),
             new_shapes_outside_height_7000=sum(r[2]['prior_normalized_height']>7000 for r in fresh),
             new_shapes_outside_height_and_gap=sum(r[2]['prior_normalized_height']>7000 and
                 r[2]['minimum_primitive_gap']>1000000 for r in fresh),
             new_seeds_sha256=hashlib.sha256(opts.new_seeds.read_bytes()).hexdigest(),
             raw_sha256=hashlib.sha256(opts.raw.read_bytes()).hexdigest(),rectangles=records,witnesses=witnesses)
    opts.receipt.write_text(json.dumps(out,indent=2)+'\n')
    print({k:v for k,v in out.items() if k!='rectangles'},flush=True)

if __name__=='__main__':main()
