#!/usr/bin/env python3
"""Counterexample-guided synthesis for generic periodic coverings.

Only test forms are executed by the test suite. The caller must independently
establish scope/ownership before applying this generic tool to an open target.
"""
from __future__ import annotations
from collections import Counter
from math import gcd
from typing import Iterable
from cover_certificate import exact_int,combine_congruences
from periodic_cover import Form,Predicate,scaled_predicate
from symbolic_cover import prove_cover,check_tree,BudgetExceeded


def synthesize(form: Form,moduli: Iterable[int],*,residual_divisors: Iterable[int],
               square_divisors: Iterable[int]=(),composite_exceptions: dict[int,int]|None=None,
               allowed_residues: dict[int,Iterable[int]]|None=None,
               checkpoint: list[dict]|None=None,max_rounds:int=500,max_solver_nodes:int=100_000,
               max_cover_nodes:int=100_000,max_modulus:int=100_000,max_total_cover_nodes:int=1_000_000,
               primary_only:bool=False):
    """Find complete periodic certificates without enumerating the joint grid.

    Each round solves the finite residue CSP induced by previously discovered
    *valid* exponent pairs, then calls a symbolic universal coverage oracle.
    A failed oracle supplies another necessary constraint.  A full solution
    includes checked proof trees for the primary and every equality obligation.

    A checkpoint consists of exponent witnesses, not arbitrary user-supplied
    clauses. The constraints are rederived and validated on every resume.
    """
    ms=tuple(exact_int(m,'modulus') for m in moduli)
    if any(m<2 for m in ms) or len(set(ms))!=len(ms) or any(gcd(m,k)!=1 for i,m in enumerate(ms) for k in ms[i+1:]):
        raise ValueError('distinct pairwise coprime moduli >=2 required')
    ds=tuple(sorted(set(exact_int(d,'residual divisor') for d in residual_divisors)))
    sq=tuple(sorted(set(exact_int(d,'square divisor') for d in square_divisors)))
    if any(d<2 for d in sq) or not set(ds)<=set(ms): raise ValueError('invalid divisor set')
    facts={} if composite_exceptions is None else composite_exceptions
    if not set(facts)<=set(ds): raise ValueError('extraneous composite exception')
    for d,f in facts.items():
        exact_int(d,'exception divisor');exact_int(f,'proper factor')
        if not 1<f<d or d%f: raise ValueError('invalid proper factor')
    allow={} if allowed_residues is None else allowed_residues
    if not set(allow)<=set(ms): raise ValueError('unknown restricted modulus')
    for v in (max_rounds,max_solver_nodes,max_cover_nodes,max_modulus,max_total_cover_nodes):
        if exact_int(v,'budget')<1: raise ValueError('positive budgets required')
    if max(ms+tuple(d*d for d in sq),default=1)>max_modulus: return {'status':'budget_exhausted','reason':'modulus budget'}
    initial=[]
    for m in ms:
        dom=0
        for r in (allow[m] if m in allow else range(m)):
            exact_int(r,'allowed residue')
            if not 0<=r<m: raise ValueError('allowed residue outside canonical range')
            dom|=1<<r
        initial.append(dom)
    if not all(initial): return {'status':'infeasible_in_family','reason':'empty residue domain'}
    idx={m:i for i,m in enumerate(ms)}
    inds=tuple(idx[d] for d in ds)
    if type(primary_only) is not bool: raise ValueError("primary_only must be boolean")
    es=() if primary_only else tuple(d for d in ds if d not in facts)
    square_rules=[Predicate(d*d,0) for d in sq]
    primary=set();negative=set();history=[]
    nodes=0;propagations=0;oracle_nodes=0
    def learn(kind,a,b,d=None):
        exact_int(a,'a');exact_int(b,'b')
        if a<form.min_a or b<form.min_b: raise ValueError('checkpoint exponent below minimum')
        if any((pow(form.base_a,a,q*q)+pow(form.base_b,b,q*q))%(q*q)==0 for q in sq):
            raise ValueError('checkpoint witness already eliminated by square divisor')
        if kind=='primary':
            if d is not None: raise ValueError('unexpected divisor for primary witness')
            clause=tuple((i,1<<((form.scale*(pow(form.base_a,a,ms[i])+pow(form.base_b,b,ms[i])))%ms[i])) for i in inds)
            if clause in primary: return False
            primary.add(clause);history.append({'kind':kind,'a':a,'b':b});return True
        if kind=='exception':
            exact_int(d,'exception divisor')
            if d not in es: raise ValueError('unexpected exception divisor')
            clause=tuple((i,1<<((d+form.scale*(pow(form.base_a,a,m)+pow(form.base_b,b,m)))%m)) for i,m in enumerate(ms))
            if clause in negative: return False
            negative.add(clause);history.append({'kind':kind,'a':a,'b':b,'d':d});return True
        raise ValueError('unknown witness kind')
    for record in (checkpoint or []): learn(**record)
    def state(status,**kwargs):
        return {'status':status,'checkpoint':history,'primary_clauses':len(primary),'forbidden_tuples':len(negative),
                'solver_nodes':nodes,'propagations':propagations,'oracle_nodes':oracle_nodes,**kwargs}
    def solve():
        nonlocal nodes,propagations
        pp=sorted(primary);nn=sorted(negative);weight=[Counter() for _ in ms]
        for clause in pp:
            for i,bit in clause: weight[i][bit]+=1
        def prop(dom):
            nonlocal propagations
            changed=True
            while changed:
                changed=False
                for clause in pp:
                    if any(dom[i]==bit for i,bit in clause): continue
                    live=[(i,bit) for i,bit in clause if dom[i]&bit]
                    if not live: return False
                    if len(live)==1:
                        i,bit=live[0];dom[i]=bit;changed=True;propagations+=1
                for clause in nn:
                    if any(not dom[i]&bit for i,bit in clause): continue
                    live=[(i,bit) for i,bit in clause if dom[i]!=bit]
                    if not live: return False
                    if len(live)==1:
                        i,bit=live[0];dom[i]&=~bit;changed=True;propagations+=1
            return True
        def dfs(dom):
            nonlocal nodes
            if nodes>=max_solver_nodes: raise BudgetExceeded('total solver-node budget')
            nodes+=1
            if not prop(dom): return None
            live=[i for i,x in enumerate(dom) if x.bit_count()>1]
            if not live: return tuple(x.bit_length()-1 for x in dom)
            i=min(live,key=lambda j:(dom[j].bit_count(),-sum(weight[j].values()),j))
            bits=[];x=dom[i]
            while x:
                b=x&-x;x^=b;bits.append(b)
            for bit in sorted(bits,key=lambda b:(-weight[i][b],b)):
                child=dom.copy();child[i]=bit
                result=dfs(child)
                if result is not None: return result
            return None
        return dfs(initial.copy())
    def oracle(preds):
        nonlocal oracle_nodes
        budget=min(max_cover_nodes,max_total_cover_nodes-oracle_nodes)
        if budget<=0: raise BudgetExceeded('total oracle-node budget')
        r=prove_cover(form,preds,max_nodes=budget,max_modulus=max_modulus)
        oracle_nodes+=r.get('nodes',0)
        if r['status']=='budget_exhausted': raise BudgetExceeded(r['reason'])
        return r
    try:
        for round_number in range(1,max_rounds+1):
            assignment=solve()
            if assignment is None: return state('infeasible_in_family',rounds=round_number)
            rs=dict(zip(ms,assignment))
            preds=square_rules+[scaled_predicate(form.scale,rs[d],d) for d in ds]
            r=oracle(preds)
            if r['status']=='uncovered':
                if not learn('primary',*r['uncovered']): raise AssertionError('duplicate violated primary constraint')
                continue
            # All leaf proofs are independently traversed and checked.
            check_tree(form,preds,r['tree'],max_nodes=max_cover_nodes,max_modulus=max_modulus)
            trees={'primary':r['tree'],'exceptions':{}}
            missed=False
            for d in es:
                preds=square_rules+[scaled_predicate(form.scale,rs[m]-d,m,False) for m in ms]
                e=oracle(preds)
                if e['status']=='uncovered':
                    if not learn('exception',*e['uncovered'],d=d): raise AssertionError('duplicate violated exception constraint')
                    missed=True;break
                check_tree(form,preds,e['tree'],max_nodes=max_cover_nodes,max_modulus=max_modulus)
                trees['exceptions'][d]=e['tree']
            if missed: continue
            residue,modulus=combine_congruences(zip(assignment,ms))
            return state('primary_covered' if primary_only else 'solved',rounds=round_number,residue=residue,modulus=modulus,residues=rs,trees=trees,
                         composite_exceptions=facts)
    except (BudgetExceeded,RecursionError) as e:
        return state('budget_exhausted',reason=str(e))
    return state('budget_exhausted',reason='round budget',rounds=max_rounds)
