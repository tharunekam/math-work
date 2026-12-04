"""Verify the optimal three-odd-prime cover for the nine observed exceptional shifts."""
from itertools import combinations
from math import comb,gcd
from pathlib import Path
import json,sys
d=Path(sys.argv[1])
items=json.loads((d/'nine-offsets.json').read_text())
F=[0,1]
while len(F)<=max(q['s'] for q in items):F.append(F[-1]+F[-2])
xs=[F[q['s']]+comb(2*q['t'],q['t'])//(q['t']+1) for q in items]
assert xs==[q['shift'] for q in items] and len(set(xs))==9
def g(ids):return gcd(*(abs(xs[i]-xs[ids[0]]) for i in ids[1:]))
def odd(x):
    while x and x%2==0:x//=2
    return x
cases=[]
for ids in combinations(range(9),5):
    first=odd(g(ids))
    if first<=1:continue
    other=tuple(i for i in range(9) if i not in ids);second=odd(g(other))
    assert (first,second) in ((3,3),(5,1))
    if second>1:assert xs[ids[0]]%3!=xs[other[0]]%3
    cases.append({'five_indices':ids,'gcd_of_differences':g(ids),'remaining_gcd':g(other)})
assert len(cases)==2
factors=[next(p for p in [5,7,13] if (356-x)%p==0) for x in xs]
assert 356%5==1 and 356%7==6 and 356%13==5 and 5*7*13==455
print(json.dumps({'distinct_observed_shifts':9,'minimum_odd_screening_primes':3,'attaining_residue':356,'attaining_modulus':455,'five_element_subsets_checked':126,'only_possible_first_prime_groups':cases,'proper_divisor_each_shift_in_order':factors,'bound_for_all_residuals_to_exceed_13':max(xs)+14},indent=2))
