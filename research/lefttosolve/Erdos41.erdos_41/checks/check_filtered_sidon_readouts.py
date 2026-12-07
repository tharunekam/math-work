"""Check the exact subgroup ledgers on quadratic, nonquadratic and bounded-multiplicity readouts."""
from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path
import json


def algebra(p, modulus):
    d = len(modulus)
    size = p**d
    weight = [p**i for i in range(d)]
    def coords(x):
        return tuple(x//w%p for w in weight)
    def encode(v):
        return sum((x%p)*w for x,w in zip(v,weight))
    vectors = [coords(x) for x in range(size)]
    add = [[encode(a+b for a,b in zip(x,y)) for y in vectors] for x in vectors]
    sub = [[encode(a-b for a,b in zip(x,y)) for y in vectors] for x in vectors]
    def times(x,y):
        c = [0]*(2*d-1)
        for i,a in enumerate(x):
            for j,b in enumerate(y):
                c[i+j]+=a*b
        for i in reversed(range(d,2*d-1)):
            for j,t in enumerate(modulus):
                c[i-d+j]-=c[i]*t
        return encode(c[:d])
    mul = [[times(x,y) for y in vectors] for x in vectors]
    assert all(0 not in row[1:] for row in mul[1:])
    def power(x,n):
        v=1
        while n:
            if n%2:
                v=mul[v][x]
            x=mul[x][x]
            n//=2
        return v
    return add,sub,power


def verify(p,mod,exponent):
    add,sub,power = algebra(p,mod)
    d=len(mod)
    size=p**d
    f=[power(x,exponent) for x in range(size)]
    g=max(max(Counter(sub[f[add[x][u]]][f[x]] for x in range(size)).values()) for u in range(1,size))
    spaces=[]
    for j in range(d+1):
        space={0}
        for a in f[:p**j]:
            if a not in space:
                line=[0]
                for _ in range(1,p):
                    line.append(add[line[-1]][a])
                space={add[x][y] for x,y in product(space,line)}
        spaces.append(space)
    ledgers=[]
    for m in range(d):
        H=p**m*len(spaces[m])
        for n in range(m+1,d+1):
            lhs=Fraction(0)
            sizes=0
            pairs=0
            for j in range(m+1,n+1):
                shell=range(p**(j-1),p**j)
                F=p**j*len(spaces[j])
                lhs+=Fraction(len(shell)**2,F)
                sizes+=len(shell)
                local=sum(x!=y and sub[x][y]<p**m and sub[f[x]][f[y]] in spaces[m]
                          for x,y in product(shell,repeat=2))
                assert (local+len(shell))*F>=len(shell)**2*H
                pairs+=local
            assert pairs<=g*(H-1)
            assert lhs<=Fraction(g*(H-1)+sizes,H)
            ledgers.append([m,n,pairs,g*(H-1)])
    def diff(values,k):
        return [sub[values[add[x][k]]][values[x]] for x in range(size)]
    second=[diff(diff(f,a),b) for a,b in product((1,p,p*p),repeat=2)
            if a<size and b<size]
    nonquadratic=any(len(set(r))>1 for r in second)
    assert not (p==3 and exponent==14) or nonquadratic and g==1
    return dict(p=p,mod=mod,exponent=exponent,difference_multiplicity=g,
                certified_nonquadratic=nonquadratic,span_sizes=list(map(len,spaces)),ledgers=ledgers)


def main():
    reports=[verify(3,[2,1,0,0],e) for e in (2,14,4)]+[verify(5,[2,0],e) for e in (2,3,4)]
    out=Path(__file__).with_name('filtered-sidon-readouts-checks.json')
    out.write_text(json.dumps(reports,indent=2)+'\n')
    print([(x['p'],x['exponent'],x['difference_multiplicity'],x['certified_nonquadratic']) for x in reports])


if __name__=='__main__':
    main()
