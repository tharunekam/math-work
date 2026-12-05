"""Exact checks for the mixed-digit pair-energy implication, Python 3 stdlib."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
import json


def pair_collisions(words, weights, ordinary=False):
    counts = Counter()
    for i, x in enumerate(words):
        for j, y in enumerate(words):
            key = tuple(a+b for a, b in zip(x, y)) if ordinary else tuple(
                tuple(sorted((a, b))) for a, b in zip(x, y)
            )
            counts[key] += weights[i] * weights[j]
    return sum(t*t for t in counts.values())


def is_b3(labels):
    sums = [sum(t) for t in combinations_with_replacement(labels, 3)]
    return len(sums) == len(set(sums))


def digit(a, q, r):
    return a % q, (a // q) % r


def encode(a, q, r, alphabets):
    x, y = digit(a, q, r)
    u, v = (4**(len(alphabet)+1) for alphabet in alphabets)
    return 1 + 4**alphabets[0].index(x) + u*4**alphabets[1].index(y) + u*v*(a//(q*r))


laws = 0
for dims, bound in [((2, 2), 5), ((2, 3), 3), ((2, 2, 2), 2)]:
    words = list(product(*(range(d) for d in dims)))
    K = Fraction(1)
    for d in dims:
        K *= Fraction(2*d-1, d**3)
    for w in product(range(bound), repeat=len(words)):
        n = sum(w)
        if n:
            e = pair_collisions(words, w)
            assert e * K.denominator >= n**4 * K.numerator
            assert pair_collisions(words, w, ordinary=True) >= e
            if min(w) == max(w):
                assert e * K.denominator == n**4 * K.numerator
            laws += 1

recodings = 0
for size in range(1, 6):
    for labels in combinations(range(1, 17), size):
        if not is_b3(labels):
            continue
        for q, r, alph in [(3, 4, ((0, 2), (0, 1, 3))), (4, 3, ((0, 1, 3), (1, 2)))]:
            X = [a for a in labels if all(z in t for z, t in zip(digit(a, q, r), alph))]
            if not X:
                continue
            Y = [encode(a, q, r, alph) for a in X]
            U = 4**sum(len(t)+1 for t in alph)
            assert len(Y) == len(set(Y)) and is_b3(Y)
            counts = Counter((a+b) % U for a in Y for b in Y)
            E = sum(n*n for n in counts.values())
            words = [digit(a, q, r) for a in X]
            original = Counter((a+b) % (q*r) for a in X for b in X)
            assert sum(n*n for n in original.values()) >= pair_collisions(words, [1]*len(X))
            assert E >= pair_collisions(words, [1]*len(X))
            recodings += 1

seven_upper = Fraction(20000, 5746) * Fraction(27, 35)**5
assert 243**2 > 7**5 and seven_upper < 1
H, J, E0 = 2624, 391, 64540
assert H == 8*(2*(3*8**2+4)-8**2) and J == 2*(3*8**2+4)-1
assert E0 == 3*8*H + 4*J
trial_base = Fraction(E0**3, 7*H**4)
ten_fifth = (Fraction(20000,5746)*trial_base**10)**5 * Fraction(H,J)**2
assert ten_fifth < Fraction(908,1000)**5
joint_words = list(product(range(7), repeat=2))
robust = 0
for a in range(1, 41):
    weights = [((x+a*y+3*x*y)**2 + a*x + y) % 5 for x, y in joint_words]
    n = sum(weights)
    if not n:
        continue
    energy = Fraction(pair_collisions(joint_words, weights), n**4)
    potential = Fraction(sum(w*(H if x<3 else J)*(H if y<3 else J)
                             for (x,y), w in zip(joint_words, weights)), n)
    assert energy * E0**6 >= potential**4
    outside = sum(w*((x>=3)+(y>=3)) for (x,y), w in zip(joint_words, weights))
    assert potential**n >= H**(2*n-outside) * J**outside
    robust += 1
print(json.dumps({
    "integer_weight_laws": laws, "b3_recodings": recodings,
    "five_base7_upper_using_cstar_05746": str(seven_upper),
    "base7_trial_joint_laws": robust, "ten_digit_one_percent_bound_below": "0.908",
    "allowed_residues": 243, "modulus": 7**5,
}, sort_keys=True))
