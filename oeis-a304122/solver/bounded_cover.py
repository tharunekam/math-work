#!/usr/bin/env python3
"""Exact finite-window CRT search with independently checkable divisor certificates.

This generic solver has no open-problem-specific configuration. It searches only
for certificates using the supplied divisor sets and residue restrictions.
An exhausted finite family does NOT establish that the conjecture is true.
"""
from __future__ import annotations
from dataclasses import asdict
from math import prod
from bisect import bisect_right
from cover_certificate import Problem, Witness, pairs, propose, verify, exact_int, merge_congruences
from certificate_cli import parse_config, read_json
from symbolic_cover import BudgetExceeded


def search(config, lower, upper, *, max_nodes=1_000_000, max_pairs=200_000,
           max_residues=100_000, max_bits=16_384, max_equalities=2_000_000,
           max_mask_bytes=128*1024*1024, max_option_work=20_000_000, optimized=True):
    """Search [lower,upper] exactly within a caller-supplied divisor family.

    Return one verified finite certificate, a complete finite-family exclusion,
    or a resource-budget result. Exponents are never artificially truncated.
    """
    form, ms, ds, sq, facts, allowed = parse_config(config)
    for k,v in locals().copy().items():
        if k in ('lower','upper','max_nodes','max_pairs','max_residues','max_bits','max_equalities','max_mask_bytes','max_option_work'):
            exact_int(v,k)
    if not 0<=lower<=upper or min(max_nodes,max_pairs,max_residues,max_bits,max_equalities,max_mask_bytes,max_option_work)<1:
        raise ValueError('invalid interval or resource bounds')
    if type(optimized) is not bool: raise ValueError('optimized must be boolean')
    if upper.bit_length()>max_bits:
        return {'status':'budget_exhausted','reason':'candidate bit budget'}
    if sum(len(allowed[m]) if m in allowed else m for m in ms)>max_residues:
        return {'status':'budget_exhausted','reason':'residue budget'}
    if any(not allowed[m] for m in allowed):
        return {'status':'infeasible_in_window_and_family','reason':'empty residue domain','nodes':0}
    # All pairs relevant to ANY n in the interval. Equal shifts may be merged
    # for the search because squarefreeness and residual divisibility depend
    # only on t, not its decomposition. The certificate retains each pair.
    P=Problem(upper,form.base_a,form.base_b,form.scale,form.min_a,form.min_b)
    shifts=set(); pair_count=0; eliminated=0
    for a,b,t,p in pairs(P):
        pair_count+=1
        if pair_count>max_pairs:
            return {'status':'budget_exhausted','reason':'exponent pair budget'}
        if any(t%(q*q)==0 for q in sq):
            eliminated+=1
        else:
            shifts.add(form.scale*t)
    shifts=sorted(shifts)
    full=(1<<len(shifts))-1
    # If p=d and no supplied proper divisor of d exists, that n is invalid
    # independently of all the other exponent pairs. Composite d is allowed.
    minimal=[d for d in ds if not any(1<e<d and d%e==0 for e in ds)]
    if len(shifts)*len(minimal)>max_equalities:
        return {'status':'budget_exhausted','reason':'equality table budget'}
    bad={s+d for s in shifts for d in minimal if lower<=s+d<=upper}
    # One residue choice per modulus; bit j means shift j is divisible in
    # the corresponding residual. Moduli not in ds only impose restrictions.
    domains={m:tuple(allowed[m]) if m in allowed else tuple(range(m)) for m in ms}
    mask_estimate=sum(100*len(domains[m])+((len(shifts)+7)//8+40)*min(len(shifts),len(domains[m]))
                      for m in ms if m in ds)
    if mask_estimate>max_mask_bytes:
        return {'status':'budget_exhausted','reason':'conservative mask memory budget'}
    masks={}; possible={}
    for m in ms:
        by_residue={r:0 for r in domains[m]}
        if m in ds:
            for j,s in enumerate(shifts):
                r=s%m
                if r in by_residue: by_residue[r]|=1<<j
        masks[m]=by_residue
        union=0
        for v in by_residue.values(): union|=v
        possible[m]=union
    # High-coverage, small-domain moduli first. Heuristic only: no pruning
    # depends on the order or bit counts.
    order=sorted(ms,key=lambda m:(-possible[m].bit_count()/len(domains[m]),len(domains[m]),m))
    suffix=[0]*(len(order)+1)
    for i in range(len(order)-1,-1,-1): suffix[i]=suffix[i+1]|possible[order[i]]
    stats={'nodes':0,'pruned_no_interval':0,'pruned_uncovered':0,'leaves':0,'excluded_equalities':0,'forced_assignments':0,'pruned_cardinality':0,'option_work':0}
    def first(r,m): return lower+(r-lower)%m
    def cutoff(uncovered):
        if uncovered==0: return upper
        j=(uncovered&-uncovered).bit_length()-1
        return min(upper,shifts[j]+1)
    def dfs(i,r,m,covered):
        if stats['nodes']>=max_nodes: raise BudgetExceeded('node budget')
        stats['nodes']+=1
        n0=first(r,m)
        if n0>upper:
            stats['pruned_no_interval']+=1;return None
        # If a shift cannot be covered by any remaining choice, the candidate
        # must be below its admissibility threshold s+2. Valid for EVERY
        # completion of the partial residue assignment.
        impossible=full&~(covered|suffix[i])
        bound=cutoff(impossible)
        if n0>bound:
            stats['pruned_uncovered']+=1;return None
        if i==len(order):
            stats['leaves']+=1
            # At a leaf, impossible equals all uncovered shifts. Every n<=bound
            # meets primary coverage. Equality is the only remaining exception.
            n=n0
            while n<=bound and n in bad:
                stats['excluded_equalities']+=1;n+=m
            if n<=bound: return n
            return None
        d=order[i]; un=full&~covered
        # Prioritize coverage of low shifts, then total newly covered shifts.
        def rank(z):
            v=masks[d][z]&un
            low=(v&-v).bit_length()-1 if v else len(shifts)+1
            return (low,-v.bit_count(),z)
        for z in sorted(domains[d],key=rank):
            r2,m2=merge_congruences(r,m,z,d)
            ans=dfs(i+1,r2,m2,covered|masks[d][z])
            if ans is not None: return ans
        return None
    def kth_set_bit(mask,k):
        # 0-based kth set bit, selected by prefix counts (no exponent loop).
        lo=0;hi=mask.bit_length()-1
        while lo<hi:
            mid=(lo+hi)//2
            if (mask&((1<<(mid+1))-1)).bit_count()>k: hi=mid
            else: lo=mid+1
        return lo
    domain_sets={d:set(domains[d]) for d in ms}
    def options(d,n0,step,bound):
        max_j=min(d-1,(bound-n0)//step)
        out=[];inv=pow(step,-1,d)
        work=min(len(domains[d]),max_j+1)
        stats['option_work']+=work
        if stats['option_work']>max_option_work: raise BudgetExceeded('residue-option work budget')
        if max_j+1<len(domains[d]):
            for j in range(max_j+1):
                n=n0+j*step;z=n%d
                if z in domain_sets[d]:out.append((z,n,masks[d][z]))
        else:
            for z in domains[d]:
                j=((z-n0)*inv)%d
                if j<=max_j:out.append((z,n0+j*step,masks[d][z]))
        return out
    def opt_dfs(remaining,n0,step,covered,bound):
        if stats['nodes']>=max_nodes: raise BudgetExceeded('node budget')
        stats['nodes']+=1
        while True:
            if n0>bound:
                stats['pruned_no_interval']+=1;return None
            un=full&~covered
            if not remaining:
                bound=min(bound,cutoff(un));stats['leaves']+=1
                n=n0
                while n<=bound and n in bad:
                    stats['excluded_equalities']+=1;n+=step
                return n if n<=bound else None
            choices={};unions={};once=0;multiple=0;cap=0
            for d in remaining:
                opts=options(d,n0,step,bound)
                if not opts:
                    stats['pruned_no_interval']+=1;return None
                choices[d]=opts
                uni=0;localmax=0
                for _,_,v in opts:
                    v&=un;uni|=v;localmax=max(localmax,v.bit_count())
                unions[d]=uni
                multiple|=once&uni;once|=uni;cap+=localmax
            bound=min(bound,cutoff(un&~once))
            if n0>bound:
                stats['pruned_uncovered']+=1;return None
            # At most cap currently uncovered shifts can ever be covered.
            # Consequently the (cap+1)-th smallest uncovered shift cannot be
            # below n-1 for ANY feasible descendant. Even overlapping masks
            # only make cap an overestimate, so this pruning is sound.
            if cap<un.bit_count():
                bound=min(bound,shifts[kth_set_bit(un,cap)]+1)
                if n0>bound:
                    stats['pruned_cardinality']+=1;return None
            required=un&((1<<bisect_right(shifts,n0-2))-1)
            unique=required&once&~multiple
            forced=None
            for d in remaining:
                opts=choices[d]
                # A required shift with exactly one supporting modulus must
                # use that modulus's unique matching residue. Several such
                # shifts can contradict one another within the same modulus.
                u=unique&unions[d]
                if u:
                    k=(u&-u).bit_length()-1;z=shifts[k]%d
                    if (masks[d][z]&u)!=u:
                        stats['pruned_uncovered']+=1;return None
                    forced=(d,next(o for o in opts if o[0]==z));break
                if len(opts)==1:forced=(d,opts[0]);break
            if forced is not None:
                d,(z,n,v)=forced
                remaining=tuple(x for x in remaining if x!=d)
                n0=n;step*=d;covered|=v;stats['forced_assignments']+=1
                continue
            d=min(remaining,key=lambda d:(len(choices[d]),-(unions[d]&required).bit_count(),-unions[d].bit_count(),d))
            rest=tuple(x for x in remaining if x!=d)
            def rank(opt):
                z,n,v=opt;v&=un
                return (-(v&required).bit_count(),-v.bit_count(),n,z)
            for z,n,v in sorted(choices[d],key=rank):
                if n>bound:continue
                ans=opt_dfs(rest,n,step*d,covered|v,bound)
                if ans is not None:return ans
            return None
    common={'interval':[lower,upper],'pairs_at_upper':pair_count,'square_eliminated_at_upper':eliminated,
            'distinct_active_shifts':len(shifts),'exceptional_values':len(bad),'modulus':prod(ms)}
    try:
        n=opt_dfs(tuple(order),lower,1,0,upper) if optimized else dfs(0,0,1,0)
    except (BudgetExceeded,RecursionError) as e:
        return {'status':'budget_exhausted','reason':str(e),**common,**stats}
    if n is None:
        return {'status':'infeasible_in_window_and_family',**common,**stats}
    p=Problem(n,form.base_a,form.base_b,form.scale,form.min_a,form.min_b)
    ws,missed=propose(p,sq,ds)
    if missed: raise AssertionError('internal coverage inconsistency')
    counts=verify(p,ws)
    result={'status':'finite_certificate',**common,**stats,'n':n,
            'finite':{'problem':asdict(p),'witnesses':[asdict(w) for w in ws]},'verified_counts':counts}
    verify_result(config,result)
    return result


def verify_result(config,result):
    """Independent finite check; ignores search stats, cutoffs and CRT tables."""
    form,ms,ds,sq,facts,allowed=parse_config(config)
    if result.get('status')!='finite_certificate': raise ValueError('not a complete finite certificate')
    n=exact_int(result['n'],'n');low,high=result['interval']
    exact_int(low,'low');exact_int(high,'high')
    if not 0<=low<=n<=high: raise ValueError('candidate outside claimed interval')
    p=Problem(**result['finite']['problem'])
    if p!=Problem(n,form.base_a,form.base_b,form.scale,form.min_a,form.min_b):
        raise ValueError('candidate does not match configured representation')
    if any(n%m not in rs for m,rs in allowed.items()): raise ValueError('residue restriction violation')
    ws=[Witness(**w) for w in result['finite']['witnesses']]
    if any(w.d not in (sq if w.kind=='square' else ds) for w in ws):
        raise ValueError('certificate uses a divisor outside prescribed family')
    return {'accepted':True,'n':n,'counts':verify(p,ws)}


def main():
    import argparse,json,sys
    from pathlib import Path
    ap=argparse.ArgumentParser(description=__doc__)
    sub=ap.add_subparsers(dest='command',required=True)
    s=sub.add_parser('search');s.add_argument('config');s.add_argument('lower',type=int);s.add_argument('upper',type=int);s.add_argument('--output',required=True)
    s.add_argument('--max-nodes',type=int,default=1_000_000);s.add_argument('--max-pairs',type=int,default=200_000)
    v=sub.add_parser('verify');v.add_argument('packet')
    args=ap.parse_args()
    try:
        if args.command=='verify':
            p=read_json(args.packet);print(json.dumps(verify_result(p['config'],p['result']),sort_keys=True));return 0
        config=read_json(args.config)
        r=search(config,args.lower,args.upper,max_nodes=args.max_nodes,max_pairs=args.max_pairs)
        p=Path(args.output);temp=p.with_name(p.name+'.tmp')
        temp.write_text(json.dumps({'config':config,'result':r},indent=2,sort_keys=True)+'\n');temp.replace(p)
        print(json.dumps({k:v for k,v in r.items() if k!='finite'},sort_keys=True))
        return {'finite_certificate':0,'infeasible_in_window_and_family':1,'budget_exhausted':75}[r['status']]
    except (ValueError,TypeError,KeyError,OSError) as e:
        print(json.dumps({'accepted':False,'error':str(e)}),file=sys.stderr);return 2

if __name__=='__main__': raise SystemExit(main())
