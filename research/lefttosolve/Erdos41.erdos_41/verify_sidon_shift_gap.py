"""Exact integer verification of correlated Sidon fourth moments."""
from collections import defaultdict
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, combinations_with_replacement
import json
from pathlib import Path


def add(a,b):
    return a[0]+b[0], a[1]+b[1]


def mul(a,b):
    return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]


def bar(a):
    return a[0], -a[1]


def norm(a):
    return a[0]**2+a[1]**2


def check(row, shift, weighted):
    phases = [(1,0),(0,1),(-1,0),(0,-1)]
    weights = [mul(phases[(j*j+1)%4],(1+(j%3 if weighted else 0),0))
               for j in range(len(row))]
    moved = [mul(w, phases[(x*shift)%4]) for x,w in zip(row,weights)]
    hist = defaultdict(lambda:(0,0))
    for x,u in zip(row,weights):
        for y,v in zip(row,moved):
            hist[x-y] = add(hist[x-y],mul(u,bar(v)))
    moment_abs = sum(norm(z) for z in hist.values())
    moment_square = (0,0)
    for k,z in hist.items():
        moment_square = add(moment_square,mul(z,hist[-k]))
    repeated = (0,0)
    for u,v in zip(weights,moved):
        z = mul(u,bar(v))
        repeated=add(repeated,mul(z,z))
    energy=sum(norm(w) for w in weights)
    diag=sum(norm(w)**2 for w in weights)
    w0=hist[0]
    assert moment_abs == energy**2+norm(w0)-diag
    assert moment_square == add(mul((2,0),mul(w0,w0)),(-repeated[0],-repeated[1]))
    assert norm(repeated) <= diag**2


def main():
    rows=cases=0
    for n in range(2,7):
        for tail in combinations(range(1,19),n-1):
            row=(0,*tail)
            pairs=[x+y for x,y in combinations_with_replacement(row,2)]
            if len(pairs)!=len(set(pairs)): continue
            rows+=1
            for shift in range(4):
                for weighted in [False,True]:
                    check(row,shift,weighted)
                    cases+=1
    r=F(4,5)
    gap=(1-r*r)*(3*r*r-1)
    err=8*(r+F(82,100))*F(5,2)+F(7,2)*(1+3*r*r)+F(166,100)*7
    assert r+F(5,2*192)<=F(82,100)
    assert 1+r*r+F(7,2*192)<=F(166,100)
    assert err<55 and F(55,192)<gap
    gain=F(1,192**2)-F(4,2**20)-F(30,2**22)
    assert gain>F(1,2**16)
    print(json.dumps({"sidon_rows":rows,"weighted_fourth_checks":cases,
      "correlated_gap":str(gap),"perturbation_factor":str(err),"single_rank_gain":str(gain),
      "source_sha256":sha256(Path(__file__).read_bytes()).hexdigest()},sort_keys=True))


if __name__=="__main__":
    main()

