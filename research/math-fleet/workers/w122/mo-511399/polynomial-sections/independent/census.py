"""Exhaustive cross-check for t=sum(a_i/2)x^i, -8 <= a_i <= 8, i<=3."""
from itertools import product
from collections import Counter
import json

def trim(a):
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a

def multiply(a,b):
    r = [0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):
            r[i+j] += u*v
    return trim(r)

def square(p):
    # For integer p, a rational polynomial square root is integral (Gauss's lemma).
    # The candidate with constant term 4 is unique and determined coefficient by coefficient.
    assert p[0] == 16
    if len(p)%2 == 0:
        return False
    q=[4]
    for k in range(1, len(p)//2+1):
        numerator = p[k] - sum(q[i]*q[k-i] for i in range(1,k))
        d,r=divmod(numerator,8)
        if r:
            return False
        q.append(d)
    return multiply(q,q)==p

counts=Counter()
found=[]
for coeffs in product(range(-8,9), repeat=4):
    a=trim(list(coeffs))
    t_minus_1=a.copy()
    t_minus_1[0]-=2
    p=multiply(multiply([2,2],[2,*a]),[4,*multiply(t_minus_1,t_minus_1)])
    counts[len(a)-1]+=1
    if square(p):
        found.append(a)
expected=[[0],[2],[6,2],[8,8]]
assert sorted(found)==sorted(expected)
print(json.dumps({'coefficient_denominator':2, 'numerator_range':[-8,8],
        'max_degree':3,'tested':sum(counts.values()),'by_degree':dict(sorted(counts.items())),
        'square_cases_ascending_coefficients_of_2t':sorted(found)},indent=2))
