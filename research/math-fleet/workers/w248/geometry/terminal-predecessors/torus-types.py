"""Check the four exact matrix types and every simultaneous rational linear system."""
from itertools import combinations, product
from fractions import Fraction
from math import gcd,lcm
import json


def mul(x,y):
    a,b,c,d=x;e,f,g,h=y
    return (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)


def inv(x):
    a,b,c,d=x
    return (d,-b,-c,a)


def equations(A,B):
    cols=[]
    for i in range(4):
        x=tuple(int(j==i) for j in range(4))
        cols.append(tuple(a-b for a,b in zip(mul(x,A),mul(B,x))))
    return tuple(zip(*cols))


def kernel(rows):
    mat=[[Fraction(c) for c in row] for row in rows]
    pivots=[];r=0
    for c in range(4):
        choices=next((j for j in range(r,len(mat)) if mat[j][c]),None)
        if choices is None:
            continue
        mat[r],mat[choices]=mat[choices],mat[r]
        val=mat[r][c]
        mat[r]=[z/val for z in mat[r]]
        for j in range(len(mat)):
            if j!=r and mat[j][c]:
                val=mat[j][c];mat[j]=[z-val*t for z,t in zip(mat[j],mat[r])]
        pivots.append(c);r+=1
    assert r>=3
    if r==4:
        return None
    c=next(i for i in range(4) if i not in pivots)
    x=[Fraction(0)]*4;x[c]=1
    for j,k in enumerate(pivots):
        x[k]=-mat[j][c]
    denom=lcm(*(q.denominator for q in x))
    result=tuple(int(q*denom) for q in x)
    if next(k for k in result if k)<0:
        result=tuple(-k for k in result)
    assert gcd(*result)==1
    a,b,c,d=result;assert a*d-b*c!=0
    return result


def main():
    T=(1,1,0,1);S=(0,-1,1,0)
    W={e:(2,e,e,1) for e in (1,-1)}
    E={e:(3,-e,e,0) for e in (1,-1)}
    for e in W:
        C=T if e==1 else inv(T)
        assert mul(mul(C,W[e]),inv(C))==E[e]
        assert mul(mul(inv(S),W[e]),S)==inv(W[e])
    types=list(W.values())+list(E.values())
    assert all(mul(a,b)!=mul(b,a) for a,b in combinations(types,2))
    choices=[p for A in types for p in (A,inv(A))]
    count=0;good=0;reps=set()
    for A,C in combinations(types,2):
        for B,D in product(choices,repeat=2):
            count+=1
            out=kernel(equations(A,B)+equations(C,D))
            if out:
                good+=1;reps.add(out)
    print(json.dumps(dict(fixed_types=types,systems=count,rank_three=good,
                          rank_four=count-good,rational_output_lines=sorted(reps)),separators=(',',':')))


if __name__=='__main__':
    main()
