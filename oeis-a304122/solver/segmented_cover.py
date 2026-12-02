#!/usr/bin/env python3
"""Exact finite certificate sieve on a bounded arithmetic progression.

Generic implementation only. A candidate is retained iff every relevant shift
has a supplied square obstruction or a supplied proper residual divisor.
No claim of primality follows from rejection. No target-specific search.
"""
from math import gcd
from dataclasses import asdict
from cover_certificate import Problem, pairs, propose, verify, exact_int
from certificate_cli import parse_config, read_json
from bounded_cover import verify_result


def progression_mask(n0, step, count, modulus, residue, lower_value=None):
    """Bit j iff n0+j*step congruent to residue, and >= lower_value."""
    if not count:
        return 0
    g = gcd(step, modulus)
    delta = residue - n0
    if delta % g:
        return 0
    period = modulus // g
    j = 0 if period == 1 else (delta // g * pow(step // g, -1, period)) % period
    floor = 0 if lower_value is None else max(0, (lower_value-n0+step-1)//step)
    if j < floor:
        j += ((floor-j+period-1)//period)*period
    if j >= count:
        return 0
    k = (count-1-j)//period+1
    # Avoid allocating an integer with modulus-sized bit length when only
    # one index is present. For k>=2, period*(k-1)<count.
    if k == 1:
        return 1 << j
    return (((1 << (period*k))-1)//((1 << period)-1)) << j


def search(config, lower, upper, *, progression_modulus=1, progression_residue=0,
           max_candidates=1_000_000, max_pairs=200_000, max_mask_work=1_000_000_000,
           max_bits=16384, sparse_threshold=64):
    form, ms, ds, sq, facts, allowed = parse_config(config)
    for name in ('lower','upper','progression_modulus','progression_residue','max_candidates',
                 'max_pairs','max_mask_work','max_bits','sparse_threshold'):
        exact_int(locals()[name], name)
    if not (0<=lower<=upper and progression_modulus>=1 and 0<=progression_residue<progression_modulus
            and min(max_candidates,max_pairs,max_mask_work,max_bits)>=1 and sparse_threshold>=0):
        raise ValueError('invalid interval, progression, or budgets')
    n0=lower+(progression_residue-lower)%progression_modulus
    step=progression_modulus
    count=max(0,(upper-n0)//step+1)
    stats={'interval':[lower,upper],'progression_modulus':step,'progression_residue':progression_residue,
           'candidate_slots':count,'shifts_checked':0,'mask_work':0,'sparse_checks':0,'pairs_at_upper':0}
    def result(status,reason=None,**extras):
        return {'status':status,**stats,**({'reason':reason} if reason is not None else {}),**extras}
    if upper.bit_length()>max_bits or step.bit_length()>max_bits:
        return result('budget_exhausted','integer bit budget')
    if count>max_candidates:
        return result('budget_exhausted','candidate slot budget')
    if count==0:
        return result('infeasible_in_window_and_family')
    mask=(1<<count)-1
    # Allowed residues are independent of the representation obligations.
    for m,rs in allowed.items():
        stats['mask_work']+=len(rs)*count
        if stats['mask_work']>max_mask_work:
            return result('budget_exhausted','mask work budget')
        good=0
        for r in rs:
            good|=progression_mask(n0,step,count,m,r)
        mask&=good
        if not mask:
            return result('infeasible_in_window_and_family')
    # All pairs up to the largest surviving n. A smaller n cannot create
    # new admissible pairs. Square elimination is exact and n-independent.
    effective_upper=n0+(mask.bit_length()-1)*step
    shifts=set()
    for a,b,t,p in pairs(Problem(effective_upper,form.base_a,form.base_b,form.scale,form.min_a,form.min_b)):
        stats['pairs_at_upper']+=1
        if stats['pairs_at_upper']>max_pairs:
            return result('budget_exhausted','pair budget')
        if not any(t%(q*q)==0 for q in sq):
            shifts.add(form.scale*t)
    # Shift obligations activate at n=s+2. A proper divisor d exists iff
    # n=s mod d and n>=s+2d, with no separate equality-exception set.
    for s in sorted(shifts):
        if n0+(mask.bit_length()-1)*step<s+2:
            break
        stats['shifts_checked']+=1
        if mask.bit_count()<=sparse_threshold:
            v=mask
            while v:
                low=v&-v;j=low.bit_length()-1;v^=low
                p=n0+j*step-s
                stats['sparse_checks']+=1
                stats['mask_work']+=max(1,len(ds))
                if stats['mask_work']>max_mask_work:
                    return result('budget_exhausted','sparse work budget')
                if p>=2 and not any(1<d<p and p%d==0 for d in ds):
                    mask^=low
        else:
            # Shrink the dense work to the last surviving index.
            width=mask.bit_length()
            stats['mask_work']+=max(1,len(ds))*width
            if stats['mask_work']>max_mask_work:
                return result('budget_exhausted','mask work budget')
            prefix=min(width,max(0,(s+1-n0)//step+1))
            good=(1<<prefix)-1
            for d in ds:
                good|=progression_mask(n0,step,width,d,s%d,s+2*d)
            mask&=good
        if not mask:
            return result('infeasible_in_window_and_family')
    n=n0+((mask&-mask).bit_length()-1)*step
    problem=Problem(n,form.base_a,form.base_b,form.scale,form.min_a,form.min_b)
    witnesses,missed=propose(problem,sq,ds)
    if missed:
        raise AssertionError('internal sieve inconsistency')
    r=result('finite_certificate',n=n,surviving_candidates=mask.bit_count(),
             finite={'problem':asdict(problem),'witnesses':[asdict(w) for w in witnesses]},
             verified_counts=verify(problem,witnesses))
    verify_packet(config,r)
    return r


def verify_packet(config,result):
    """Uses the existing finite verifier, not the segmented sieve or CRT search."""
    checked=verify_result(config,result)
    m=exact_int(result['progression_modulus'],'progression modulus')
    r=exact_int(result['progression_residue'],'progression residue')
    if not (m>=1 and 0<=r<m and checked['n']%m==r):
        raise ValueError('progression restriction violation')
    return checked


def main():
    import argparse,json,sys
    from pathlib import Path
    p=argparse.ArgumentParser(description=__doc__);sub=p.add_subparsers(dest='mode',required=True)
    s=sub.add_parser('search');s.add_argument('config');s.add_argument('lower',type=int);s.add_argument('upper',type=int)
    s.add_argument('--step',type=int,default=1);s.add_argument('--residue',type=int,default=0)
    s.add_argument('--max-candidates',type=int,default=1_000_000);s.add_argument('--max-mask-work',type=int,default=1_000_000_000)
    s.add_argument('--output',required=True)
    v=sub.add_parser('verify');v.add_argument('packet');a=p.parse_args()
    if a.mode=='verify':
        data=read_json(a.packet);print(json.dumps(verify_packet(data['config'],data['result']),sort_keys=True));return 0
    c=read_json(a.config);r=search(c,a.lower,a.upper,progression_modulus=a.step,progression_residue=a.residue,
                                 max_candidates=a.max_candidates,max_mask_work=a.max_mask_work)
    dest=Path(a.output);tmp=dest.with_name(dest.name+'.tmp');tmp.write_text(json.dumps({'config':c,'result':r},sort_keys=True,indent=2)+'\n');tmp.replace(dest)
    print(json.dumps({k:v for k,v in r.items() if k!='finite'},sort_keys=True))
    return {'finite_certificate':0,'infeasible_in_window_and_family':1,'budget_exhausted':75}[r['status']]

if __name__=='__main__':
    raise SystemExit(main())
