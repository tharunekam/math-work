"""Enumerate and reduce the within-fibre data for the cyclic 22-point search."""
from itertools import combinations,permutations
from math import gcd
from pathlib import Path
from parity22 import quotient_matrices,parity

N=22
def normalized(B):
    return min(tuple(sorted((x-y)%N for x in B)) for y in B)
def distance(x,y):
    return min((x-y)%N,(y-x)%N)
def generate():
    four=sorted({normalized(S) for S in combinations(range(N),4)
                 if len({distance(x,y) for x,y in combinations(S,2)}-{11})==6})
    records=[]
    for A in four:
        used={distance(x,y) for x,y in combinations(A,2)}
        records.extend(A+p for p in permutations(sorted(set(range(1,11))-used)))
    assert len(four)==80 and len(records)==1920
    ids={record:k for k,record in enumerate(records)}
    units=[u for u in range(N) if gcd(u,N)==1]
    group=[]
    for u in units:
        for p in permutations([5,6,7]):
            group.append([ids[normalized([u*x for x in row[:4]])+
                       tuple(distance(0,u*row[i]) for i in (4,)+p)] for row in records])
    assert len(group)==60
    transforms=[min(range(60),key=lambda g:group[g][i]) for i in range(len(records))]
    return records,group,transforms
if __name__=='__main__':
    records,group,transforms=generate()
    with Path('shape-data.txt').open('w') as out:
        for r in records:print(*r,file=out)
        for row in group:print(*row,file=out)
        print(*transforms,file=out)
    with Path('forms.txt').open('w') as out:
        for m in quotient_matrices():
            count,forms=parity(m)
            for form in sorted(forms):
                print(*(x for a,b in form for vec in (a,b) for x in vec),file=out)
