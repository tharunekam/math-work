"""Exact checks of signed multiplicities, cyclic inversion and Parseval for 1–6 slots."""
from collections import Counter
from itertools import product
from math import prod
from finite_rounded_residue_filter import ordinary_b3

PRIME = 2_013_265_921
GENERATOR = 31


def audit(groups, signs, modulus):
    counts = Counter(sum(s*x for s, x in zip(signs, xs)) % modulus for xs in product(*groups))
    total = prod(len(g) for g in groups)
    roots = [pow(GENERATOR, h * ((PRIME - 1) // modulus), PRIME) for h in range(modulus)]
    assert len(set(roots)) == modulus
    spectrum = []
    for root in roots:
        value = 1
        for group, sign in zip(groups, signs):
            value *= sum(pow(root, (sign*x) % modulus, PRIME) for x in group)
            value %= PRIME
        spectrum.append(value)
    for r in range(modulus):
        inverse = sum(spectrum[h] * pow(roots[h], (-r) % modulus, PRIME) for h in range(modulus))
        assert (inverse - modulus * counts[r]) % PRIME == 0
    exact = modulus * sum(c*c for c in counts.values()) - total**2
    transformed = sum(spectrum[h] * spectrum[-h] for h in range(1, modulus))
    assert (exact - transformed) % PRIME == 0
    return modulus


def main():
    row = [0]
    candidate = 1
    while len(row) < 10:
        if ordinary_b3(row + [candidate]):
            row.append(candidate)
        candidate += 1
    tuples_checked = residue_identities = disjoint_cases = 0
    for p, q in [(17, 5), (24, 7), (59, 17)]:
        rounded = [p*x // q for x in row]
        assert ordinary_b3(rounded)
        for k in range(1, 7):
            groups = [rounded[(2*j)%8 : (2*j)%8+3] for j in range(k)]
            for signs in product([-1,1], repeat=k):
                for modulus in (2,3,4,5,6,8,10,12,15):
                    residue_identities += audit(groups, signs, modulus)
                    tuples_checked += 1
                if k <= 3:
                    separate = [rounded[3*j:3*j+3] for j in range(k)]
                    integers = [sum(s*x for s,x in zip(signs, xs)) for xs in product(*separate)]
                    assert len(set(integers)) == len(integers)
                    disjoint_cases += 1
    print(f"rounded rows=3 orders=1..6 signed convolution and Parseval cases={tuples_checked} "
          f"exact modular inversion identities={residue_identities} "
          f"integer-label injectivity cases={disjoint_cases}")


if __name__ == "__main__":
    main()
