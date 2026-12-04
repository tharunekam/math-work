"""Exact positive-gap feasibility for one negative indexed term and 4 or 5 nonconstant terms."""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product, accumulate
from math import gcd, lcm
from collections import Counter
import json


def plus(a,b):
    return tuple(x+y for x,y in zip(a,b))


def minus(a,b):
    return tuple(x-y for x,y in zip(a,b))


def rref(rows,n):
    table=[list(map(Fraction,r)) for r in rows]
    pivot_row=0
    for i in range(n):
        source=next((j for j in range(pivot_row,len(table)) if table[j][i]),None)
        if source is None:
            continue
        table[pivot_row],table[source]=table[source],table[pivot_row]
        value=table[pivot_row][i]
        table[pivot_row]=[t/value for t in table[pivot_row]]
        for j,row in enumerate(table):
            if j!=pivot_row and row[i]:
                table[j]=[v-row[i]*p for v,p in zip(row,table[pivot_row])]
        pivot_row+=1
    if any(row[-1] for row in table[pivot_row:]):
        return None,None
    if pivot_row<n:
        return pivot_row,None
    return pivot_row,tuple(row[-1] for row in table[:n])


def vertices(rows,n):
    affine=[tuple(r)+(0,) for r in rows]+[(1,)*n+(1,)]
    rank,_=rref(affine,n)
    if rank is None:
        return set()
    vertices=set()
    for zeros in combinations(range(n),n-rank):
        constraints=[tuple(int(i==j) for i in range(n))+(0,) for j in zeros]
        _,v=rref(affine+constraints,n)
        if v is not None and min(v)>=0:
            vertices.add(v)
    return vertices


def run(n):
    exponent=[tuple(int(j<=i) for j in range(n)) for i in range(n)]
    result=[]
    for zi in range(1,n-2):
        z=exponent[zi]
        positive=[e for i,e in enumerate(exponent) if i!=zi]
        supply=set(positive)|{plus(a,b) for a,b in combinations_with_replacement(positive,2)}|{plus(z,z)}
        demand=[z]+[plus(z,p) for p in positive]
        # A row of one sign cannot annihilate a vector of strictly positive gaps.
        choices=[]
        for e in demand:
            options=set(minus(e,t) for t in supply)
            choices.append(sorted(row for row in options if min(row)<0<max(row) or not any(row)))
        stats=Counter()
        shapes=set()
        for rows in product(*choices):
            stats["systems"]+=1
            vv=vertices(rows,n)
            if not vv or any(max(v[i] for v in vv)==0 for i in range(n)):
                continue
            stats["strictly_feasible_systems"]+=1
            assert len(vv)==1, (rows,vv)
            v=vv.pop()
            scale=lcm(*(x.denominator for x in v))
            gaps=tuple(int(scale*x) for x in v)
            norm=gcd(*gaps)
            shapes.add(tuple(accumulate(x//norm for x in gaps)))
        result.append({"negative_rank":zi+1,"stats":dict(stats),"supports":sorted(shapes)})
    return result


if __name__=="__main__":
    print(json.dumps({str(n):run(n) for n in (4,5)},indent=2))
