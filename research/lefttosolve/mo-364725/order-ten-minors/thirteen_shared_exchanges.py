"""Audit all common binary-and-ternary large bases at a thirteen-edge apex."""
import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations

def small_faces(k):
    return [sum(1 << j for j in a) for a in combinations(range(9), k)]

edges, triangles = small_faces(2), small_faces(3)

def incidence(e, t):
    if e & t != e:
        return 0
    return (-1) ** (e & ((t ^ e) - 1)).bit_count()

def coefficient_matrix(rows, columns, D):
    n=len(rows)
    B=[[incidence(e,t) for t in columns] for e in rows]
    a=[[Fraction(v) for v in row] + [Fraction(i==j) for j in range(n)] for i,row in enumerate(B)]
    for j in range(n):
        i=next(i for i in range(j,n) if a[i][j])
        a[j],a[i]=a[i],a[j]
        pivot=a[j][j]
        a[j]=[v/pivot for v in a[j]]
        for i in range(n):
            if i!=j and a[i][j]:
                s=a[i][j]
                a[i]=[v-s*w for v,w in zip(a[i],a[j])]
    C=[[int(D*x) for x in row[n:]] for row in a]
    assert all(sum(B[i][k]*C[k][j] for k in range(n))==D*(i==j) for i in range(n) for j in range(n))
    return C

def records(path):
    with open(path) as stream:
        lines=stream.read().splitlines()
    assert lines[-1].startswith("exceptions ")
    count=0
    for l in lines:
        z=l.split()
        if z[:1]!=["exception"]:
            continue
        j=z.index("columns")
        count+=1
        yield list(map(int,z[3:j])),list(map(int,z[j+1:])),int(z[1])
    assert count==int(lines[-1].split()[1])

def boundaries(path12):
    for oldE,oldT,D in records(path12):
        assert D==5
        for e in edges:
            if e in oldE or any(e&t==e for t in oldT):
                continue
            E=oldE+[e]
            for t in triangles:
                if e&t!=e or sum(x&t==x for x in E)<2:
                    continue
                yield E,oldT+[t],5

def audit(E,T,D):
    n=len(E)
    assert n==13 and len(T)==n
    C=coefficient_matrix(E,T,D)
    good=bad=single=0
    for t in triangles:
        v=[incidence(e,t) for e in E]
        support=[j for j in range(n) if v[j]]
        if len(support)==1:
            single+=1
        if len(support)<2 or t in T:
            continue
        vals=[abs(sum(row[j]*v[j] for j in support)) for row in C]
        if 1 in vals:
            good+=1
        elif any(x%D for x in vals):
            bad+=1
    return single,good,bad

if __name__=="__main__":
    for origin,iterator in [("nonsparse",records(sys.argv[1])),("singleton_row",boundaries(sys.argv[2]))]:
        count=0
        risks=[]
        for E,T,D in iterator:
            assert D%2 and D%3 and D>1
            c,g,b=audit(E,T,D)
            count+=1
            if b: risks.append(13+c+g)
        print(origin,"tested",count,"unconditional_exchanges",count-len(risks),"risk_thresholds",sorted(Counter(risks).items()),flush=True)
