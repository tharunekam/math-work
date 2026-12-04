"""Exact divisor enumeration for one or two HH arcs cancelling one common long-edge pole."""
import argparse
import hashlib
import json
from collections import Counter
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path

from paired_audit import acyclic, context, group
from reciprocal_obstruction import is_zero_function
from reconstruct_general import residues


def jump_choices(need, arity):
    # sum 1/d_i = N/D, after stripping the universal factor 1/2.
    n,d=need.numerator,need.denominator
    if not n:return []
    def allowed(j):return 0<abs(j)<=186 and j%2==0
    if arity==1:return [(d//n,)] if d%n==0 and allowed(d//n) else []
    result=set()
    # (N*x-D)(N*y-D)=D^2 includes all signed jump solutions.
    for t in range(1,isqrt(d*d)+1):
        if d*d%t:continue
        for t1 in [t,-t]:
            t2=d*d//t1
            if (t1+d)%n or (t2+d)%n:continue
            x,y=(t1+d)//n,(t2+d)//n
            if x==y or not allowed(x) or not allowed(y):continue
            assert Q(1,x)+Q(1,y)==need
            result.add(tuple(sorted((x,y))))
    return sorted(result)


def hh(p,d):return (p-d//2,p+d//2)


def build(equal,arity):
    ctx=context();prefix,tail,O,I,_,outs,ins,_=ctx;cap=prefix+tail
    mandatory={u:group(u,1,True) for u in range(3,184,2)}
    def eligible(es):
        return all(a in outs and b in ins and b!=143 for a,b in es) and acyclic(cap+es)
    mandatory={u:g for u,g in mandatory.items() if eligible(g)};assert len(mandatory)==40
    physical={u:cap+es for u,es in mandatory.items()}
    fixedO={a for a,b in cap};fixedI={b for a,b in cap}
    lowF=[r for r in range(4,39,2) if -r not in fixedI]
    lowR=[r for r in range(2,39,2) if -r not in fixedO]
    assert len(lowF)==13 and len(lowR)==15
    rows=[];seen=set()
    for rf in lowF:
        for rr in lowR:
            if (rf==rr)!=equal:continue
            for sf in (-1,1):
                for sr in (-1,1):
                    center_jumps=jump_choices(Q(sr,rr)-Q(sf,rf),arity)
                    for ds in center_jumps:
                        for p in range(187):
                            u,v=p-sf*rf,p-sr*rr
                            if not 0<=u<=186 or not 0<=v<=186:continue
                            outside=[hh(p-2*sf*rf,sf*rf),hh(p-2*sr*rr,-sr*rr)]
                            middle=[hh(p,j) for j in ds]
                            es=[(u,-rf),(-rr,v),*outside,*middle]
                            if any(min(e)<0 or max(e)>186 for e in outside+middle):continue
                            if not eligible(es):continue
                            assert len(es)==len(set(es))==4+arity
                            eskey=tuple(sorted(es))
                            if eskey in seen:continue
                            compat=[c for c,g in physical.items() if acyclic(g+es)]
                            if not compat:continue
                            seen.add(eskey)
                            assert not residues(es) and is_zero_function(es)
                            nout={a for a,b in es if a>=0};nin={b for a,b in es if b>=0}
                            assert len(nout)==len(nin)==3+arity
                            odd=sum(a%2 for a in nout)-sum(b%2 for b in nin)
                            rows.append({'edges':es,'u':u,'v':v,'radius':rf if rf==rr else None,'forward_radius':rf,'reverse_radius':rr,
                                         'orientation':'forward' if u<v else 'reverse','shared_pole':p,
                                         'forward_pole_side':sf,'reverse_pole_side':sr,'shared_HH_jumps':ds,
                                         'odd_high_out_minus_in':odd,'compatible_mandatory_centers':compat})
    return rows


def main():
    p=argparse.ArgumentParser();p.add_argument('--distinct-radii',action='store_true');p.add_argument('--arity',choices=(1,2),type=int,default=2);args=p.parse_args()
    rows=build(not args.distinct_radii,args.arity)
    suffix=('distinct' if args.distinct_radii else 'equal')+f'-{args.arity}HH'
    folder=Path(__file__).parent;output=folder/f'C181-joint-{suffix}.json';output.write_text(json.dumps(rows,separators=(',',':'))+'\n')
    counts=Counter((row['forward_radius'],row['reverse_radius']) for row in rows)
    summary={'source':143,'floating_sink':True,'arity':args.arity,'distinct_radii':args.distinct_radii,'rows':len(rows),
             'directional_low_radius_counts':{f'{a}/{b}':c for (a,b),c in sorted(counts.items())},
             'odd_high_out_minus_in_counts':dict(Counter(row['odd_high_out_minus_in'] for row in rows)),
             'max_abs_jump':186,'coefficient':'N/D=sr/rr - sf/rf in reduced form, where p=u+sf*rf=v+sr*rr.',
             'two_jump_equation':'(N*x-D)(N*y-D)=D^2, with signed, distinct, nonzero, even jumps x,y and both endpoints in 0..186.',
             'actual_high_slots_each_direction':3+args.arity,'actual_extra_low_slots_each_direction':1,'all_eligible_primary_centers_recorded':True,
             'rational_interpolation_each_row':True,'frozen_plus_infinite_bulk_cycle_cutoff':482,
             'library_sha256':hashlib.sha256(output.read_bytes()).hexdigest(),'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    (folder/f'C181-joint-{suffix}-summary.json').write_text(json.dumps(summary,indent=2)+'\n')
    print(json.dumps(summary))
if __name__=='__main__':main()
