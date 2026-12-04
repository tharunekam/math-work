from itertools import product
from math import lcm

# The two possible signed reciprocal relations at radii <= 11.
R = 11
D = lcm(*range(1, R + 1))
patterns = set()
for signs in product((-1, 0, 1), repeat=R):
    if sum(s * (D // r) for r, s in enumerate(signs, 1)) == 0:
        patterns.add(tuple(s * r for r, s in enumerate(signs, 1) if s))
assert len(patterns) == 5
assert patterns == {(), (2, -3, -6), (-2, 3, 6), (1, -2, -3, -6), (-1, 2, 3, 6)}
# Each nonempty midpoint c appears as the last possible incident edge at its
# leftmost vertex c-6. An endpoint contributes one incidence, 3 is internal.
masks = []
for pat in patterns:
    source = target = 0
    for signed in pat:
        source |= 1 << (6 + signed)
        target |= 1 << (6 - signed)
    masks.append((source, target))
def advance(states, want):
    ans = set()
    for so, si in states:
        for ao, ai in masks:
            if ao & so or ai & si:
                continue
            no, ni = so | ao, si | ai
            if (no & 1) + 2 * (ni & 1) == want:
                ans.add((no >> 1, ni >> 1))
    return ans
states = advance(advance({(0, 0)}, 2), 1)
prior = {}
k = 2
while states and frozenset(states) not in prior:
    for first, last in [(1,2),(2,1)]:
        if (0,0) in advance(advance(states,first),last):
            print('degree-feasible end after',k,'regular/initial vertices',first,last)
    print(k,len(states)) if k < 40 or k % 100 == 0 else None
    prior[frozenset(states)]=k
    states=advance(states,3)
    k += 1
print('terminated',k,'states',len(states),'repeat source',prior.get(frozenset(states)))
