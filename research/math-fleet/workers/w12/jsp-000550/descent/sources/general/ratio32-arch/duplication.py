"""Recover the genus-two Kummer duplication tuple and prove its coefficient bound."""
import ast
import itertools
import json
import math
from pathlib import Path

here = Path(__file__).resolve().parent
monomials = list(itertools.combinations_with_replacement(range(4), 4))
monomials.remove((1, 1, 3, 3))
def features(point):
    return [math.prod(point[j] for j in e) for e in monomials]

pairs = {}
for line in (here / "dup_samples.txt").read_text().splitlines():
    p, q = map(tuple, ast.literal_eval(line.removeprefix("SAMPLE ")))
    assert pairs.setdefault(p, q) == q
rows = []
for p, q in pairs.items():
    vals = features(p)
    j = min((j for j in range(4) if q[j]), key=lambda j: abs(q[j]))
    for i in range(4):
        if i == j:
            continue
        row = [0] * 136
        row[i*34:(i+1)*34] = [q[j]*v for v in vals]
        row[j*34:(j+1)*34] = [-q[i]*v for v in vals]
        h = math.gcd(*row)
        rows.append([v//h for v in row])
def null_vector(prime):
    basis = {}
    for row in rows:
        a = [x%prime for x in row]
        for k,b in sorted(basis.items()):
            if a[k]:
                c=a[k]
                a=[(x-c*y)%prime for x,y in zip(a,b)]
        if not any(a):
            continue
        k=next(k for k,x in enumerate(a) if x)
        inv=pow(a[k],-1,prime)
        basis[k]=[x*inv%prime for x in a]
        if len(basis)==135:
            break
    assert sorted(basis)==list(range(135))
    sol=[0]*135+[1]
    for k,b in sorted(basis.items(),reverse=True):
        sol[k]=-sum(x*y for x,y in zip(b[k+1:],sol[k+1:]))%prime
    return sol
coeff=[0]*136
mod=1
for prime in (65537,65539,65543,65551,65557):
    assert all(prime%i for i in range(2,math.isqrt(prime)+1))
    r=null_vector(prime)
    inv=pow(mod,-1,prime)
    coeff=[x+mod*((y-x)*inv%prime) for x,y in zip(coeff,r)]
    mod*=prime
    small=[(x+mod//2)%mod-mod//2 for x in coeff]
    if all(not sum(x*y for x,y in zip(small,row)) for row in rows):
        break
else:
    raise ArithmeticError("increase the CRT modulus")
assert all(any(sum(x*y for x,y in zip(small[j*34:(j+1)*34],features(p))) for j in range(4)) for p in pairs)
norms=[sum(map(abs,small[j*34:(j+1)*34])) for j in range(4)]
print(json.dumps({"distinct_inputs":len(pairs),"modular_rank":135,"last_prime":prime,"coefficients":small,"one_norms":norms},indent=2))
