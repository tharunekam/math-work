"""Find all possible exceptional angular orders for two positive squared radial terms.

Perform coefficient comparisons in Q(zeta_840) for sqrt(d)*(z+z^-1),
where d is a squarefree divisor of 210. A translation by a nonzero rational
requires proportional nonconstant vectors with distinct normalized constants.
"""
from collections import defaultdict
from fractions import Fraction
from functools import reduce
from math import gcd, lcm
import json
from pathlib import Path

from check_rational_shells import cyclotomic, divisors


def power_vectors(n):
    f=cyclotomic(n)
    a=[1]+[0]*(len(f)-2)
    p=[]
    for _ in range(n):
        p.append(a)
        z=a[-1]
        a=[-z*f[0]]+[a[i-1]-z*f[i] for i in range(1,len(a))]
    assert a==p[0]
    return p


def fundamental(d):
    return d if d%4==1 else 4*d


def main():
    from sympy import kronecker_symbol
    order=840
    basis=power_vectors(order)
    constants=set()
    grouped=defaultdict(list)
    for d in divisors(210):
        D=fundamental(d)
        # A positive rational multiple of sqrt(d) suffices in this calculation.
        terms=[(a*(order//D),int(kronecker_symbol(D,a))) for a in range(D)
               if kronecker_symbol(D,a)]
        assert order%D==0
        for j in range(order//2+1):
            vector=[0]*len(basis[0])
            for k,sign in terms:
                plus=basis[(k+j)%order]
                minus=basis[(k-j)%order]
                vector=[v+sign*(x+y) for v,x,y in zip(vector,plus,minus)]
            m=order//gcd(order,j)
            step=reduce(gcd,vector[1:],0)
            if not step:
                constants.add(m)
                continue
            key=tuple(x//step for x in vector[1:])
            grouped[key].append((m,d,j,Fraction(vector[0],step),step))
    translated=set(constants)
    proportional=set()
    mixed_pairs=set()
    for group in grouped.values():
        if len({r[3] for r in group})>1:
            translated.update(r[0] for r in group)
            for a in group:
                for b in group:
                    if a[3]!=b[3]:
                        mixed_pairs.add(tuple(sorted([a[0],b[0]])))
        # At zero translation the two products of radii must differ. Normalize
        # one radical to one, and allow a positive rational scalar in each term.
        # For the same squarefree class the Gauss normalization is identical.
        for a in group:
            for b in group:
                if a[3]==b[3] and (a[1]!=b[1] or a[4]!=b[4]) and 60%a[0]==0 and 60%b[0]==0:
                    proportional.update((a[0],b[0]))
    # Constant traces allow arbitrary positive scalar adjustments when both
    # traces are nonzero and have the same sign. Zero traces have order four.
    orders=sorted(translated|proportional)
    print(json.dumps({"field_order":order,"squarefree_radicals":divisors(210),
          "constant_trace_orders":sorted(constants),"nonzero_translation_angular_orders":sorted(translated),
          "zero_translation_nonconstant_orders":sorted(proportional),
          "translated_pairs_of_nonconstant_orders":sorted(mixed_pairs),
          "union_orders":orders,"universal_period":lcm(*orders)},indent=2))


if __name__=="__main__":
    main()
