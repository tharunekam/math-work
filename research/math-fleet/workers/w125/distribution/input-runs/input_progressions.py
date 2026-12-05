"""Two-digit/three-digit congruence obstructions for progressions of A087597 input indices."""
from math import gcd, isqrt
from itertools import groupby
import json

def tri(n):
    return n*(n+1)//2

def difference(word):
    return int(''.join(str(abs(int(x)-int(y))) for x,y in zip(word,word[1:])) or '0')

def physical_solution(n):
    y=difference(str(tri(n)))
    return isqrt(8*y+1)**2 == 8*y+1

def check(k):
    width=k+1
    q=10**width
    p=5**k
    period=2*q
    residues={tri(j)%p for j in range(2*p)}
    def padded(n):
        return difference(str(tri(n)%q).zfill(width))%p in residues
    exceptions=[]
    n=0
    while tri(n)<10**k:
        if physical_solution(n) and not padded(n):
            exceptions.append(n)
        n+=1
    permitted=[padded(n) or n in exceptions for n in range(period)]
    best=ordinary=0
    for d in range(1,period,2):
        if gcd(d,10)!=1: continue
        cycle=[permitted[i*d%period] for i in range(period)]
        assert not all(cycle)
        maximum=max(sum(1 for _ in group) for value,group in groupby(cycle*2) if value)
        if d==1: ordinary=maximum
        if maximum>best: best=maximum
    eligible={str(length):sorted({a%200 for a in range(period)
              if all(permitted[(a+s)%period] for s in range(length))})
              for length in (8,9,10)}
    return {'start_classes_modulo_200':eligible,'output_modulus':p,'period':period,'exception_classes_added':exceptions,
            'accepted_classes':sum(permitted),'maximum_unit_stride_run':best,
            'maximum_ordinary_run':ordinary}
results=[check(1),check(2)]
assert [(x['maximum_unit_stride_run'],x['maximum_ordinary_run']) for x in results]==[(18,10),(12,10)]
assert all(physical_solution(n) for n in range(6,13))
print(json.dumps(results,indent=2))
