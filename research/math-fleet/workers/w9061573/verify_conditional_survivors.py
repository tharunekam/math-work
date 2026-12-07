"""Exact, old-survivor-normalized two-child check."""
from fractions import Fraction
from math import isqrt


def prime(value):
    return value >= 2 and all(value % d for d in range(2, isqrt(value) + 1))


old = [p for p in range(2, 72) if prime(p)]
survivors = [n for n in range(1, 350) if all(n % p for p in old)]
weights = lambda numbers: sum((Fraction(1, n) for n in numbers), Fraction())
head_mass = weights(survivors)
child = {p: {n for n in survivors if n >= p and n % p == 4} for p in (103, 109)}
assert child == {103: {107, 313}, 109: {113, 331}}
assert len(survivors) == 51
single_slacks = [head_mass - p * weights(child[p]) for p in (103, 109)]
joint_density = Fraction(211, 11227)
excess = weights(child[103] | child[109]) - head_mass * joint_density
def scale(x):
    return x.numerator * 10**9 // x.denominator
assert list(map(scale, single_slacks)) == [2856093, 639492]
assert scale(excess) == 81710
print("Old survivors:", len(survivors), "Individual slacks times 10^9, rounded down:", *map(scale, single_slacks))
print("Joint excess times 10^9, rounded down:", scale(excess))

# Complete search among individually admissible residues, with exact pruning.
def candidates(p, other):
    admissible = []
    for a in range(p):
        seen = {n for n in survivors if n >= p and n % p == a}
        slack = head_mass - p * weights(seen)
        if seen and slack >= 0:
            admissible.append((a, seen, slack))
    return len(admissible), [item for item in admissible if other*item[2] < head_mass]

count1, arms1 = candidates(103,109)
count2, arms2 = candidates(109,103)
assert (count1,count2) == (42,40)
assert [a for a,_,_ in arms1] == [4]
assert [a for a,_,_ in arms2] == [4]
print("Unique residue pair among individually passing pairs with joint failure: (4,4)")
