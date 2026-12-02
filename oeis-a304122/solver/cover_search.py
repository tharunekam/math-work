#!/usr/bin/env python3
"""Generic exact CSP for periodic covering certificates.

This module has no named-target data and has only been run on synthetic cases.
It searches a prescribed finite family of congruence moduli, NOT the space of
all possible counterexamples or all possible covering systems.
"""
from __future__ import annotations
from dataclasses import dataclass
from math import gcd,lcm
from collections import Counter
from typing import Iterable
from cover_certificate import exact_int,power_orbit,combine_congruences
from periodic_cover import Form,verify_progression


class BudgetExceeded(Exception): pass


def signatures(form: Form, moduli: tuple[int,...],square_divisors: tuple[int,...],
               max_modulus=10_000,max_cells=2_000_000,max_signatures=100_000):
    """Finite signatures for every pair not ruled out by supplied square divisors."""
    sqmod=tuple(d*d for d in square_divisors)
    allmod=tuple(sorted(set(moduli+sqmod)))
    if allmod and max(allmod)>max_modulus: raise BudgetExceeded('modulus budget')
    orbits={};ta=tb=0;pa=pb=1
    for m in allmod:
        ap,ac=power_orbit(form.base_a,m);bp,bc=power_orbit(form.base_b,m)
        orbits[m]=(ap,ac,bp,bc)
        ta=max(ta,len(ap));tb=max(tb,len(bp));pa=lcm(pa,len(ac));pb=lcm(pb,len(bc))
    nr=max(form.min_a,ta)+pa-form.min_a;nc=max(form.min_b,tb)+pb-form.min_b
    if nr*nc>max_cells: raise BudgetExceeded(f'cell budget: {nr}x{nc}')
    def val(pre,cyc,e): return pre[e] if e<len(pre) else cyc[(e-len(pre))%len(cyc)]
    # Distinct exponent residue vectors are enough; full joint cycle guarantees
    # that every reachable pair appears in the finite Cartesian product.
    aa=set(tuple(val(orbits[m][0],orbits[m][1],a) for m in allmod)
           for a in range(form.min_a,form.min_a+nr))
    bb=set(tuple(val(orbits[m][2],orbits[m][3],b) for m in allmod)
           for b in range(form.min_b,form.min_b+nc))
    idx={m:i for i,m in enumerate(allmod)}
    sig=set()
    for av in aa:
        for bv in bb:
            if any((av[idx[m]]+bv[idx[m]])%m==0 for m in sqmod): continue
            s=tuple(form.scale*(av[idx[m]]+bv[idx[m]])%m for m in moduli)
            sig.add(s)
            if len(sig)>max_signatures: raise BudgetExceeded('signature budget')
    return sorted(sig), {'rows':nr,'cols':nc,'distinct_a':len(aa),'distinct_b':len(bb),'signatures':len(sig)}


def search(form:Form,moduli:Iterable[int],*,residual_divisors:Iterable[int],
           square_divisors:Iterable[int]=(),composite_exceptions:dict[int,int]|None=None,
           allowed_residues:dict[int,Iterable[int]]|None=None,max_nodes=100_000,
           max_constraints=300_000,**signature_limits):
    """Find a fully verified progression in the specified sufficient family.

    Each modulus is pairwise coprime. Unknown variable x_m is n mod m. For every
    reachable shift signature s not eliminated by a square divisor:
      primary: OR(x_d == s_d for selected residual divisors d)
      exception d: OR(x_m != (s_m+d) mod m for all m)
    Composite d can be handled instead by a verified proper factor.
    This formulation exactly characterizes the chosen sufficient certificate
    (which may be stronger than necessary for a mathematical counterexample).

    Search states: solved, infeasible_in_family, budget_exhausted. No budget
    exhaustion is represented as infeasibility. Final certificates are checked
    by a separate periodic verifier before returning solved.
    """
    ms=tuple(exact_int(m,'modulus') for m in moduli)
    if any(m<2 for m in ms) or len(set(ms))!=len(ms): raise ValueError('distinct moduli >=2 required')
    if any(gcd(m,k)!=1 for i,m in enumerate(ms) for k in ms[i+1:]): raise ValueError('moduli must be pairwise coprime')
    ds=tuple(sorted(set(exact_int(d,'residual divisor') for d in residual_divisors)))
    sq=tuple(sorted(set(exact_int(d,'square divisor') for d in square_divisors)))
    if any(d<2 for d in sq) or not set(ds)<=set(ms): raise ValueError('invalid divisor set')
    facts={} if composite_exceptions is None else composite_exceptions
    if not set(facts)<=set(ds): raise ValueError('extraneous composite exception')
    for d,f in facts.items():
        exact_int(d,'exception divisor'); exact_int(f,'proper factor')
        if not 1<f<d or d%f: raise ValueError('invalid proper factor')
    allow={} if allowed_residues is None else allowed_residues
    if not set(allow)<=set(ms): raise ValueError('unknown restricted modulus')
    if max_nodes<1 or max_constraints<1: raise ValueError('positive budgets required')
    if max(ms+tuple(d*d for d in sq),default=1)>signature_limits.get('max_modulus',10_000):
        return {'status':'budget_exhausted','reason':'modulus budget'}
    domains=[]
    for m in ms:
        vals=range(m) if m not in allow else allow[m]
        v=0
        for r in vals:
            exact_int(r,'allowed residue')
            if not 0<=r<m: raise ValueError('allowed residue outside canonical range')
            v|=1<<r
        domains.append(v)
    if not all(domains): return {'status':'infeasible_in_family','reason':'empty residue domain'}
    try: sig,stats=signatures(form,ms,sq,**signature_limits)
    except BudgetExceeded as e: return {'status':'budget_exhausted','reason':str(e)}
    idx={m:i for i,m in enumerate(ms)}
    inds=tuple(idx[d] for d in ds)
    ps=sorted(set(tuple(s[i] for i in inds) for s in sig))
    # Deduplicate forbidden complete tuples, bound before materializing them.
    es=[d for d in ds if d not in facts]
    if len(ps)+len(sig)*len(es)>max_constraints:
        return {'status':'budget_exhausted','reason':'constraint budget',**stats}
    forbidden=sorted(set(tuple((v+d)%m for v,m in zip(s,ms)) for s in sig for d in es))
    stats.update(primary_clauses=len(ps),forbidden_tuples=len(forbidden))
    if ps and not inds: return {'status':'infeasible_in_family','reason':'no primary covering divisor',**stats}
    primary=[tuple((i,1<<r) for i,r in zip(inds,p)) for p in ps]
    negatives=[tuple((i,1<<r) for i,r in enumerate(p)) for p in forbidden]
    weight=[Counter() for _ in ms]
    for clause in primary:
        for i,bit in clause: weight[i][bit]+=1
    nodes=0;propagations=0
    def propagate(doms):
        nonlocal propagations
        changed=True
        while changed:
            changed=False
            for clause in primary:
                # Satisfied when at least one value is forced to its covering residue.
                if any(doms[i]==bit for i,bit in clause): continue
                live=[(i,bit) for i,bit in clause if doms[i]&bit]
                if not live: return False
                if len(live)==1:
                    i,bit=live[0]
                    if doms[i]!=bit: doms[i]=bit;changed=True;propagations+=1
            for clause in negatives:
                # Clause already satisfied if a forbidden coordinate is impossible.
                if any(not (doms[i]&bit) for i,bit in clause): continue
                live=[(i,bit) for i,bit in clause if doms[i]!=bit]
                if not live: return False
                if len(live)==1:
                    i,bit=live[0];doms[i]&=~bit;changed=True;propagations+=1
        return True
    def dfs(doms):
        nonlocal nodes
        if nodes>=max_nodes: raise BudgetExceeded('search node budget')
        nodes+=1
        if not propagate(doms): return None
        live=[i for i,x in enumerate(doms) if x.bit_count()>1]
        if not live: return tuple(x.bit_length()-1 for x in doms)
        i=min(live,key=lambda j:(doms[j].bit_count(),-sum(weight[j].values()),j))
        x=doms[i]; bits=[]
        while x:
            b=x&-x;x^=b;bits.append(b)
        bits.sort(key=lambda b:(-weight[i][b],b))
        for b in bits:
            child=doms.copy();child[i]=b
            out=dfs(child)
            if out is not None: return out
        return None
    try: sol=dfs(domains)
    except BudgetExceeded as e: return {'status':'budget_exhausted','reason':str(e),'nodes':nodes,'propagations':propagations,**stats}
    stats.update(nodes=nodes,propagations=propagations)
    if sol is None: return {'status':'infeasible_in_family',**stats}
    r,M=combine_congruences(zip(sol,ms))
    em={d:list(ms) for d in es}
    try:
        verified=verify_progression(form,r,M,square_divisors=sq,residual_divisors=ds,
                                    exception_moduli=em,composite_exceptions=facts,
                                    max_orbit_modulus=signature_limits.get('max_modulus',10_000),
                                    max_cells=signature_limits.get('max_cells',2_000_000))
    except ValueError as e:
        if 'resource limit' in str(e): return {'status':'budget_exhausted','reason':str(e),**stats}
        raise
    if not verified['accepted']: raise AssertionError('CSP output failed periodic verification')
    return {'status':'solved','residue':r,'modulus':M,'residues':dict(zip(ms,sol)),
            'certificate':verified,**stats}
