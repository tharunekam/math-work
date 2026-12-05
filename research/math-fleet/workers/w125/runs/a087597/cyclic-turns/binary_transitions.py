"""Check the four binary transition indicators for all pointed words up to width 12."""
from itertools import combinations, product
from math import gcd
import json


def squarefree_part(n):
    s = 1
    p = 2
    while p * p <= n:
        odd = False
        while n % p == 0:
            n //= p
            odd = not odd
        if odd:
            s *= p
        p += 1
    return s * n


def main():
    count = 0
    for w in range(1, 13):
        s = squarefree_part(10**w - 1)
        powers = [10**j for j in range(w)]
        R = sum(powers)
        assert R % s == 0
        for bits in product(range(2), repeat=w):
            mask = [0] * 4
            for j, x in enumerate(bits):
                y = bits[(j + 1) % w]
                mask[2 * x + y] += powers[j]
            for low, high in combinations(range(10), 2):
                a = high - low
                digits = [low + a * bit for bit in bits]
                B = sum(x * p for x, p in zip(digits, powers))
                U = V = 0
                for j, x in enumerate(digits):
                    diff = x - digits[(j + 1) % w]
                    U += max(diff, 0) * powers[j]
                    V += max(-diff, 0) * powers[j]
                assert gcd(s, B, U, V) == gcd(s, *(a * z for z in mask))
                count += 1
    print(json.dumps(dict(widths=[1, 12], unordered_alphabets=45,
                          pointed_pattern_alphabet_pairs=count), sort_keys=True))


if __name__ == "__main__":
    main()
