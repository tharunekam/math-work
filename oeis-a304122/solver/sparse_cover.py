"""Generic primary-cover to explicit finite disproof conversion.
No open-target search is performed here. Only synthetic examples are tested.
"""
from dataclasses import asdict
from math import prod
from cover_certificate import exact_int, Problem, powers_upto, propose, verify, Witness
from periodic_cover import Predicate, scaled_predicate
from symbolic_cover import check_tree, BudgetExceeded
from certificate_cli import parse_config, canonical_int_map


def checked_primary(config, result, *, max_nodes=100_000, max_modulus=100_000):
    form, ms, ds, sq, facts, allowed = parse_config(config)
    if result.get('status') != 'primary_covered':
        raise ValueError('expected primary-only search result')
    r=exact_int(result['residue'],'residue'); M=exact_int(result['modulus'],'modulus')
    if M!=prod(ms) or not 0<=r<M: raise ValueError('invalid progression')
    rs=canonical_int_map(result['residues'],'residues')
    if set(rs)!=set(ms): raise ValueError('invalid residue map')
    for m in ms:
        if exact_int(rs[m],'residue')!=r%m or (m in allowed and rs[m] not in allowed[m]):
            raise ValueError('inconsistent residue')
    rules=[Predicate(d*d,0) for d in sq]+[scaled_predicate(form.scale,r,d) for d in ds]
    check_tree(form,rules,result['trees']['primary'],max_nodes=max_nodes,max_modulus=max_modulus)
    return form,r,M,ds,sq


def construct(config, result, *, lower=0,max_nodes=100_000,max_modulus=100_000,
              max_pairs=1_000_000,max_doublings=128,max_bits=16_384):
    for val in (lower,max_pairs,max_doublings,max_bits): exact_int(val,'bound')
    if lower<0 or min(max_pairs,max_doublings,max_bits)<1: raise ValueError('invalid bound')
    form,r,M,ds,sq=checked_primary(config,result,max_nodes=max_nodes,max_modulus=max_modulus)
    n0=lower+(r-lower)%M
    K=1
    for _ in range(max_doublings):
        X=n0+(K-1)*M
        if X.bit_length()>max_bits: raise BudgetExceeded('integer bit budget')
        T=(X-2)//form.scale-1
        aa=list(powers_upto(form.base_a,form.min_a,T));bb=list(powers_upto(form.base_b,form.min_b,T))
        P=len(aa)*len(bb)
        B=len(ds)*P
        if P+B>max_pairs: raise BudgetExceeded('pair budget')
        if K>B: break
        K*=2
    else: raise BudgetExceeded('block growth budget')
    blocked=set()
    for _,u in aa:
        for _,v in bb:
            for d in ds:
                n=d+form.scale*(u+v)
                if n0<=n<=X and (n-n0)%M==0:
                    blocked.add((n-n0)//M)
    j=0
    while j in blocked: j+=1
    if j>=K: raise AssertionError('pigeonhole bound violated')
    n=n0+j*M
    problem=Problem(n,form.base_a,form.base_b,form.scale,form.min_a,form.min_b)
    ws,missed=propose(problem,sq,ds)
    if missed: raise AssertionError('checked cover and equality exclusion failed')
    counts=verify(problem,ws)
    return {'format':'primary-sparse-finite-v1','config':config,'primary':result,
            'lower':lower,'n':n,'block':{'first':n0,'length':K,'last':X,'bound':B,'forbidden_indices':len(blocked)},
            'finite':{'problem':asdict(problem),'witnesses':[asdict(w) for w in ws]},'verified_counts':counts}


def verify_finite(packet):
    """Explicit finite verification, independent of the pigeonhole and CSP algorithms."""
    if packet['format']!='primary-sparse-finite-v1': raise ValueError('invalid packet format')
    form,ms,ds,sq,facts,allowed=parse_config(packet['config'])
    p=Problem(**packet['finite']['problem'])
    n=exact_int(packet['n'],'candidate'); lower=exact_int(packet['lower'],'lower bound')
    if n!=p.n or n<lower or lower<0: raise ValueError('wrong candidate')
    if (p.base_a,p.base_b,p.scale,p.min_a,p.min_b)!=(form.base_a,form.base_b,form.scale,form.min_a,form.min_b):
        raise ValueError('wrong representation form')
    if any(n%m not in rs for m,rs in allowed.items()): raise ValueError('wrong residue class')
    counts=verify(p,(Witness(**w) for w in packet['finite']['witnesses']))
    return {'accepted':True,'n':n,'counts':counts}
