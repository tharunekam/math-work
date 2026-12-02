#!/usr/bin/env python3
"""Generic exact residue-cover verifier for two-exponential prime representations.

It does not search any named open problem.  It verifies a supplied covering of
all exponents, including non-coprime moduli, preperiods, and prime-equality
exceptions.  A full certificate proves there is no representation for ANY
nonnegative n in the supplied residue class, not merely for tested n.
"""
from __future__ import annotations
from dataclasses import dataclass
from math import gcd,lcm
from typing import Iterable
from cover_certificate import exact_int,power_orbit


@dataclass(frozen=True)
class Form:
    base_a: int
    base_b: int
    scale: int=1
    min_a: int=0
    min_b: int=0

    def __post_init__(self):
        for k,v in self.__dict__.items(): exact_int(v,k)
        if self.base_a<2 or self.base_b<2 or self.scale<1 or min(self.min_a,self.min_b)<0:
            raise ValueError('invalid form')


@dataclass(frozen=True)
class Predicate:
    # For t=A**a+B**b, mark t == residue (mod modulus) if equal=True,
    # and its complement if equal=False. modulus=1 is permitted.
    modulus: int
    residue: int
    equal: bool=True

    def __post_init__(self):
        exact_int(self.modulus,'modulus'); exact_int(self.residue,'residue')
        if self.modulus<1 or type(self.equal) is not bool:
            raise ValueError('invalid predicate')


def scaled_predicate(scale: int, rhs: int, modulus: int, equal: bool=True) -> Predicate:
    """Reduce scale*t == rhs mod modulus or its negation exactly.

    If gcd(scale,modulus) does not divide rhs, equality is always false;
    represent the constant predicate using modulus 1.
    """
    g=gcd(scale,modulus)
    if rhs%g:
        return Predicate(1,0,not equal)
    m=modulus//g
    r=0 if m==1 else (rhs//g * pow(scale//g,-1,m))%m
    return Predicate(m,r,equal)


def cover(form: Form, predicates: Iterable[Predicate], *, max_orbit_modulus: int=100_000,
          max_rows: int=100_000,max_cols: int=100_000,max_cells: int=50_000_000,
          max_bitset_bytes: int=64*1024*1024) -> dict:
    """Check whether OR of predicates holds for ALL exponent pairs.

    A proof consists of exact finite orbits plus a complete representative
    rectangle.  The checker fails closed before a resource bound is exceeded.
    A successful check never extrapolates beyond its actual exact period.
    """
    ps=list(dict.fromkeys(predicates))
    if any(p.modulus==1 and p.equal for p in ps):
        return {'covered':True,'constant_true':True,'rows':1,'cols':1}
    ps=[p for p in ps if p.modulus>1]
    if not ps:
        return {'covered':False,'uncovered':[form.min_a,form.min_b],'rows':1,'cols':1}
    moduli=sorted(set(p.modulus for p in ps))
    if max(moduli)>max_orbit_modulus:
        raise ValueError('orbit modulus exceeds resource limit; no verdict')
    orbits={}
    pre_a=pre_b=0; per_a=per_b=1
    for m in moduli:
        pa,ca=power_orbit(form.base_a,m)
        pb,cb=power_orbit(form.base_b,m)
        orbits[m]=(pa,ca,pb,cb)
        pre_a=max(pre_a,len(pa)); pre_b=max(pre_b,len(pb))
        per_a=lcm(per_a,len(ca)); per_b=lcm(per_b,len(cb))
    rows=max(form.min_a,pre_a)+per_a-form.min_a
    cols=max(form.min_b,pre_b)+per_b-form.min_b
    if rows>max_rows or cols>max_cols or rows*cols>max_cells:
        raise ValueError(f'representative rectangle {rows}x{cols} exceeds resource limit; no verdict')
    mask=(1<<cols)-1
    def val(pre,cyc,e):
        return pre[e] if e<len(pre) else cyc[(e-len(pre))%len(cyc)]
    # Bound memory conservatively: each distinct residue can require a cols-bit mask.
    predicted=sum(min(m,cols)*((cols+7)//8+96) for m in moduli)
    if predicted>max_bitset_bytes:
        raise ValueError('bitset table exceeds resource limit; no verdict')
    bitmaps={}
    for m,(pa,ca,pb,cb) in orbits.items():
        mp={}
        for j in range(cols):
            r=val(pb,cb,form.min_b+j)
            mp[r]=mp.get(r,0)|(1<<j)
        bitmaps[m]=mp
    for i in range(rows):
        a=form.min_a+i
        bits=0
        for p in ps:
            pa,ca,_,_=orbits[p.modulus]
            r=(p.residue-val(pa,ca,a))%p.modulus
            eq=bitmaps[p.modulus].get(r,0)
            bits |= eq if p.equal else (mask^eq)
            if bits==mask: break
        if bits!=mask:
            missing=mask^bits
            j=(missing&-missing).bit_length()-1
            return {'covered':False,'uncovered':[a,form.min_b+j],
                    'rows':rows,'cols':cols,'preperiod_a':pre_a,'period_a':per_a,
                    'preperiod_b':pre_b,'period_b':per_b}
    return {'covered':True,'rows':rows,'cols':cols,'preperiod_a':pre_a,'period_a':per_a,
            'preperiod_b':pre_b,'period_b':per_b}


def verify_progression(form: Form,residue: int,modulus: int,*,square_divisors: Iterable[int],
                       residual_divisors: Iterable[int],
                       exception_moduli: dict[int,list[int]],
                       composite_exceptions: dict[int,int]|None=None,**limits) -> dict:
    """Verify a universal arithmetic-progression counterexample certificate.

    First cover all exponent pairs by nonsquarefree shifts or divisibility of
    the residual p. Then for each residual divisor d, explicitly rule out p=d
    by a proper factor of d or a second covering of all exponent pairs by
    square obstructions and congruences inconsistent with n=d+scale*t.

    No primality tests or claimed factorizations are trusted. An explicit
    factor is checked using exact divisibility. Exception moduli must divide
    the progression modulus, ensuring their residue assertions follow from
    the given n congruence. No unused exception records are accepted.
    """
    exact_int(residue,'residue'); exact_int(modulus,'modulus')
    if modulus<1: raise ValueError('progression modulus must be positive')
    sq=sorted(set(exact_int(d,'square divisor') for d in square_divisors))
    co=sorted(set(exact_int(d,'residual divisor') for d in residual_divisors))
    if any(d<2 for d in sq+co): raise ValueError('divisors must be >=2')
    if any(modulus%d for d in co): raise ValueError('residual divisor must divide progression modulus')
    facts={} if composite_exceptions is None else composite_exceptions
    if set(facts)&set(exception_moduli): raise ValueError('duplicate exception method')
    if set(facts)|set(exception_moduli)!=set(co): raise ValueError('must handle exactly every residual equality')
    # Validate the entire certificate before doing any potentially large work.
    for d,f in facts.items():
        exact_int(d,'exception divisor'); exact_int(f,'proper factor')
        if not 1<f<d or d%f: raise ValueError('invalid composite-exception factor')
    for d,ms in exception_moduli.items():
        exact_int(d,'exception divisor')
        if any(type(m) is not int or m<1 or modulus%m for m in ms):
            raise ValueError('exception modulus must be a positive divisor of progression modulus')
    square_rules=[Predicate(d*d,0) for d in sq]
    rules=square_rules+[scaled_predicate(form.scale,residue,d) for d in co]
    primary=cover(form,rules,**limits)
    if not primary['covered']:
        return {'accepted':False,'stage':'primary','primary':primary}
    exceptions={}
    for d in co:
        if d in facts:
            f=exact_int(facts[d],'proper factor')
            if not 1<f<d or d%f: raise ValueError('invalid composite-exception factor')
            exceptions[d]={'covered':True,'proper_factor':f}
            continue
        ms=exception_moduli[d]
        if any(type(m) is not int or m<1 or modulus%m for m in ms):
            raise ValueError('exception modulus must be a positive divisor of progression modulus')
        rules=square_rules+[scaled_predicate(form.scale,residue-d,m,False) for m in ms]
        result=cover(form,rules,**limits)
        exceptions[d]=result
        if not result['covered']:
            return {'accepted':False,'stage':'prime_equality','divisor':d,'primary':primary,'exceptions':exceptions}
    return {'accepted':True,'residue':residue%modulus,'modulus':modulus,'primary':primary,'exceptions':exceptions}
