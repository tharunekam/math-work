#!/usr/bin/env python3
"""All even grid contact divisors for quadratic polynomials on each length-five curve."""
import argparse
import hashlib
import json
import math
import subprocess
from collections import Counter
from itertools import combinations_with_replacement
from fractions import Fraction as Q
from pathlib import Path

from classify_grid_lines import DERIV, GRID, RATIOS

PRIME=1009
HERE=Path(__file__).resolve().parent


def product(x,y,n):
    return [sum(x[i]*y[j-i] for i in range(j+1)) for j in range(n)]


def values_F(x,n):
    x2=product(x,x,n)
    x3=product(x,x2,n)
    x5=product(x3,x2,n)
    return [x5[j]-5*x3[j]+4*x[j] for j in range(n)]


def all_jets(a,b):
    out=[]
    for u,v in GRID:
        x=[Q(u),Q(1)]+[Q(0)]*8
        y=[Q(v)]+[Q(0)]*9
        values=values_F(x,10)
        for j in range(1,10):
            y[j]=(Q(b,a)*values[j]-values_F(y,j+1)[j])/DERIV[v+2]
        assert values_F(y,10)==[Q(b,a)*z for z in values]
        polys=[[1]+[0]*9,x,y,product(x,x,10),product(x,y,10),product(y,y,10)]
        out.append([list(row) for row in zip(*polys)])
    return out


def null_basis(rows):
    rows=[list(map(Q,r)) for r in rows]
    pivots=[]
    for j in range(6):
        k=len(pivots)
        p=next((i for i in range(k,len(rows)) if rows[i][j]),None)
        if p is None:continue
        rows[k],rows[p]=rows[p],rows[k]
        z=rows[k][j]
        rows[k]=[v/z for v in rows[k]]
        for i in range(len(rows)):
            v=rows[i][j]
            if i!=k and v:rows[i]=[t-v*u for t,u in zip(rows[i],rows[k])]
        pivots.append(j)
    kernel=[]
    for j in range(6):
        if j in pivots:continue
        v=[Q(0)]*6;v[j]=1
        for i,p in enumerate(pivots):v[p]=-rows[i][j]
        kernel.append(v)
    return kernel


def product_of_lines(line,other):
    a,b,c=line;A,B,C=other
    return [c*C,a*C+A*c,b*C+B*c,a*A,a*B+A*b,b*B]


def line_divisors(info):
    d={}
    for u in range(-2,3):
        key=tuple(e for e,(x,y) in enumerate(GRID) if x==u)
        d[key]=(1,0,-u)
    for l in info['complete_nonvertical_lines']:
        key=tuple(sorted(GRID.index((x,y)) for x,y,m in l['nodes'] for _ in range(m)))
        d[key]=(Q(l['slope']),-1,Q(l['intercept']))
    return d


def check(a,b,info,binary):
    jets=all_jets(a,b)
    values=[Q(v) for node in jets for row in node for v in row]
    lines=line_divisors(info)
    parity={0}
    for key in lines:
        mask=0
        for e in key: mask^=1<<e
        parity|={m^mask for m in parity}
    masks=sorted(m for m in parity if m.bit_count()<=10 and m.bit_count()%2==0)
    total=sum(math.comb(24+(10-m.bit_count())//2,(10-m.bit_count())//2) for m in masks)
    expected={}
    for l,g in combinations_with_replacement(lines,2):
        key=tuple(sorted(l+g))
        assert key not in expected
        expected[key]=product_of_lines(lines[l],lines[g])
    wire=' '.join(str(v.numerator*pow(v.denominator,-1,PRIME)%PRIME) for v in values)
    wire+=' '+' '.join(map(str,masks))
    result=subprocess.run([binary],input=wire,text=True,stdout=subprocess.PIPE,check=True)
    degrees=Counter()
    unexpected=[]
    checked=set()
    pure=0
    output=result.stdout.splitlines()
    assert output[-1]==f'tested {total}'
    for record in output[:-1]:
        rank,*p=map(int,record.split())
        assert len(p)==10 and sorted(p)==p
        mults=Counter(p)
        rows=[row for e,mult in mults.items() for row in jets[e][:mult]]
        basis=null_basis(rows)
        degrees[len(basis)]+=1
        assert len(basis)<=6-rank
        if len(basis)==1 and tuple(p) in expected:
            coeffs=expected[tuple(p)]
            assert all(sum(c*u for c,u in zip(coeffs,row))==0 for row in rows)
            checked.add(tuple(p))
            pure+=all(m%2==0 for m in mults.values())
        elif basis:
            unexpected.append(dict(profile=p,basis=[[str(z) for z in v] for v in basis]))
    assert checked==set(expected)
    return dict(total_profiles=total,pure_even_profiles=118755,modular_survivors=len(output)-1,
                exact_nullity_histogram=dict(degrees),known_product_profiles=len(checked),
                known_pure_even_profiles=pure,new_quadratic_contact_systems=unexpected)


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--binary',required=True)
    args=parser.parse_args()
    files=[Path(__file__),HERE/'contact_conics.cpp',HERE/'classify_grid_lines.py',HERE/'grid-lines.json']
    line_data=json.loads(files[-1].read_text())['cases']
    results={f'{b}/{a}':check(a,b,line_data[f'{b}/{a}'],args.binary) for a,b in RATIOS}
    print(json.dumps(dict(source_sha256={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in files},
                          prime=PRIME,results=results),indent=2))


if __name__=='__main__':main()
