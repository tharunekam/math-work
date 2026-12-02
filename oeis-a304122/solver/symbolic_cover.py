#!/usr/bin/env python3
"""Exact symbolic covering certificates for large joint periods.

The exponent domain is split into finite preperiod points and arithmetic
progression tails. Each tree leaf cites one predicate that holds throughout its
entire rectangle. A split refines one tail class by a prime factor. This can
certify infinite covers without materializing their common period.
"""
from __future__ import annotations
from dataclasses import dataclass
from functools import lru_cache
from math import gcd,lcm,isqrt
from typing import Iterable
from cover_certificate import power_orbit
from periodic_cover import Form,Predicate,scaled_predicate


class BudgetExceeded(Exception): pass


@dataclass(frozen=True)
class Domain:
    """step=0 denotes the single exponent residue; else tail progression."""
    lower: int
    residue: int
    step: int
    def least(self):
        return self.residue if self.step==0 else self.lower+(self.residue-self.lower)%self.step

    def split(self,factor:int):
        if self.step==0 or factor<2: raise ValueError('invalid split')
        m=self.step*factor
        return [Domain(self.lower,(self.residue+i*self.step)%m,m) for i in range(factor)]


def smallest_factor(n:int):
    if n<2: raise ValueError('factor requested for n<2')
    if n%2==0: return 2
    for d in range(3,isqrt(n)+1,2):
        if n%d==0: return d
    return n


class Context:
    def __init__(self,form:Form,predicates:Iterable[Predicate],max_modulus:int,max_cache_entries:int=4096):
        self.form=form; self.ps=list(dict.fromkeys(predicates))
        self.moduli=sorted(set(p.modulus for p in self.ps))
        if self.moduli and max(self.moduli)>max_modulus: raise BudgetExceeded('orbit modulus budget')
        if 2*sum(self.moduli)>2_000_000: raise BudgetExceeded('total orbit-state budget')
        self.orbits={}
        self.ta=self.tb=0;self.pa=self.pb=1
        for m in self.moduli:
            ap,ac=power_orbit(form.base_a,m);bp,bc=power_orbit(form.base_b,m)
            self.orbits[m]=(ap,ac,bp,bc)
            self.ta=max(self.ta,len(ap));self.tb=max(self.tb,len(bp))
            self.pa=lcm(self.pa,len(ac));self.pb=lcm(self.pb,len(bc))
        cache_bound=max(1,2_000_000//max(self.moduli,default=1))
        self.cached_values=lru_cache(maxsize=min(max_cache_entries,cache_bound))(self._values)

    def roots(self):
        aa=[Domain(a,a,0) for a in range(self.form.min_a,self.ta)] + [Domain(max(self.form.min_a,self.ta),0,1)]
        bb=[Domain(b,b,0) for b in range(self.form.min_b,self.tb)] + [Domain(max(self.form.min_b,self.tb),0,1)]
        return [(a,b) for a in aa for b in bb]

    def orbit(self,m,axis):
        p=self.orbits[m];return p[:2] if axis==0 else p[2:]

    def _values(self,m,axis,kind,x,g):
        pre,cyc=self.orbit(m,axis)
        if kind==0:
            v=pre[x] if x<len(pre) else cyc[(x-len(pre))%len(cyc)]
            return frozenset((v,))
        return frozenset(cyc[j] for j in range(x,len(cyc),g))

    def values(self,m,axis,domain):
        pre,cyc=self.orbit(m,axis)
        if domain.step==0: return self.cached_values(m,axis,0,domain.residue,0)
        g=gcd(domain.step,len(cyc))
        return self.cached_values(m,axis,1,(domain.residue-len(pre))%g,g)

    def truth(self,p,a,b):
        """1: always true; -1: always false; 0: mixed."""
        A=self.values(p.modulus,0,a);B=self.values(p.modulus,1,b)
        if len(A)>len(B): A,B=B,A
        anyeq=any((p.residue-u)%p.modulus in B for u in A)
        alleq=len(A)==len(B)==1 and anyeq
        if p.equal: return 1 if alleq else (-1 if not anyeq else 0)
        return 1 if not anyeq else (-1 if alleq else 0)

    def split_option(self,p,a,b):
        options=[]
        for axis,d in enumerate((a,b)):
            if d.step==0: continue
            _,cyc=self.orbit(p.modulus,axis)
            ratio=len(cyc)//gcd(d.step,len(cyc))
            if ratio>1:
                f=smallest_factor(ratio)
                # Prefer fewer branches, then refining a larger unresolved period.
                options.append((f,-ratio,axis))
        if not options: raise AssertionError('mixed predicate but no possible refinement')
        return min(options)


def prove_cover(form:Form,predicates:Iterable[Predicate],*,max_nodes:int=100_000,
                max_modulus:int=100_000,max_cache_entries:int=4096):
    """Returns covered + explicit tree, uncovered + witness, or budget_exhausted.

    Tree encoding: a node is [0, rule_index] (leaf), or [1, axis, factor,
    children] (complete split). No arbitrary ranges or assertion strings.
    Root order is the deterministic Cartesian product of preperiod and tail
    classes. Recursive depth is bounded by the total prime-factor valuations
    of the two joint periods.
    """
    try: c=Context(form,predicates,max_modulus,max_cache_entries)
    except BudgetExceeded as e: return {'status':'budget_exhausted','reason':str(e)}
    nodes=0;leaves=0;largest_depth=0;uncovered=None
    def dfs(a,b,depth):
        nonlocal nodes,leaves,largest_depth,uncovered
        nodes+=1;largest_depth=max(largest_depth,depth)
        if nodes>max_nodes: raise BudgetExceeded('node budget')
        mixed=[]
        for i,p in enumerate(c.ps):
            t=c.truth(p,a,b)
            if t==1: leaves+=1;return [0,i]
            if t==0: mixed.append(p)
        if not mixed:
            uncovered=[a.least(),b.least()]
            return None
        factor,_,axis=min(c.split_option(p,a,b) for p in mixed)
        if nodes+factor>max_nodes: raise BudgetExceeded('split budget')
        children=[]
        d=(a,b)[axis]
        for child in d.split(factor):
            node=dfs(child,b,depth+1) if axis==0 else dfs(a,child,depth+1)
            if node is None: return None
            children.append(node)
        return [1,axis,factor,children]
    roots=[]
    try:
        for a,b in c.roots():
            node=dfs(a,b,0)
            if node is None: return {'status':'uncovered','uncovered':uncovered,'nodes':nodes,'depth':largest_depth,
                                      'joint_periods':[c.pa,c.pb]}
            roots.append(node)
    except (BudgetExceeded,RecursionError) as e:
        return {'status':'budget_exhausted','reason':str(e),'nodes':nodes,'joint_periods':[c.pa,c.pb]}
    return {'status':'covered','tree':roots,'nodes':nodes,'leaves':leaves,'depth':largest_depth,
            'joint_periods':[c.pa,c.pb]}


def check_tree(form:Form,predicates:Iterable[Predicate],tree,*,max_nodes:int=100_000,
               max_modulus:int=100_000):
    """Independently traverse the supplied partition, without the search heuristic.

    Each leaf is checked by enumerating the reachable values for the cited
    *individual* modulus. The verifier does not trust the search's claimed
    truth values, period, node counts, or splitting decisions.
    """
    c=Context(form,predicates,max_modulus)
    roots=c.roots()
    if not isinstance(tree,list) or len(tree)!=len(roots): raise ValueError('missing or extra roots')
    checked=0
    # Iterative traversal avoids trusting certificate nesting depth.
    stack=[(a,b,node) for (a,b),node in zip(roots,tree)]
    while stack:
        a,b,node=stack.pop();checked+=1
        if checked>max_nodes: raise BudgetExceeded('verification node budget')
        if not isinstance(node,list) or not node or type(node[0]) is not int: raise ValueError('invalid node')
        if node[0]==0:
            if len(node)!=2 or type(node[1]) is not int or not 0<=node[1]<len(c.ps): raise ValueError('invalid leaf rule')
            p=c.ps[node[1]]
            # Separate direct modular implementation, no search truth method.
            def reachable(axis,d):
                base=form.base_a if axis==0 else form.base_b
                if d.step==0: return {pow(base,d.residue,p.modulus)}
                _,cycle=c.orbit(p.modulus,axis)
                L=len(cycle)//gcd(len(cycle),d.step)
                e=d.least()
                return {pow(base,e+j*d.step,p.modulus) for j in range(L)}
            A=reachable(0,a);B=reachable(1,b)
            if p.equal:
                valid=len(A)==len(B)==1 and (next(iter(A))+next(iter(B))-p.residue)%p.modulus==0
            else:
                valid=all((p.residue-u)%p.modulus not in B for u in A)
            if not valid: raise ValueError('leaf does not cover its rectangle')
        elif node[0]==1:
            if len(node)!=4 or type(node[1]) is not int or node[1] not in (0,1) or type(node[2]) is not int:
                raise ValueError('invalid split')
            _,axis,factor,children=node
            if factor<2 or not isinstance(children,list) or len(children)!=factor: raise ValueError('incomplete split')
            if checked+len(stack)+factor>max_nodes: raise BudgetExceeded('verification node budget')
            d=(a,b)[axis]
            for domain,child in zip(d.split(factor),children):
                stack.append((domain,b,child) if axis==0 else (a,domain,child))
        else: raise ValueError('unknown node tag')
    return {'accepted':True,'checked_nodes':checked}
