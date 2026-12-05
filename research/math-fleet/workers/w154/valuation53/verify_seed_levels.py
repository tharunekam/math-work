"""Twelve exact exclusions for v_2(e) of the unique repeated odd prime 53."""
from hashlib import sha256
from math import isqrt, prod
from pathlib import Path
import json

# Each row is (level, forced prime, generator, factorization of prime-1, further forced primes).
DATA = [
    (19, 78137786369, 3, [(2,21),(19,1),(37,1),(53,1)], []),
    (20, 815611772929, 13, [(2,22),(3,1),(53,1),(1223,1)], []),
    (21, 534639542273, 3, [(2,24),(11,1),(2897,1)], []),
    (29, 75161927681, 3, [(2,31),(5,1),(7,1)], []),
    (32, 3221225472001, 7, [(2,33),(3,1),(5,3)], [1610612736001,37,19]),
    (34, 12232066859009, 3, [(2,37),(89,1)], []),
    (36, 2754276627578881, 14, [(2,40),(3,1),(5,1),(167,1)], [2099]),
    (38, 425583017960931329, 3, [(2,39),(774131,1)], []),
    (40, 6597069766657, 5, [(2,41),(3,1)], [46004029]),
    (43, 7664123811180052481, 3, [(2,44),(5,1),(11,1),(89,2)], []),
    (45, 50524758319562753, 3, [(2,47),(359,1)], []),
    (49, 1449033180106457089, 41, [(2,50),(3,2),(11,1),(13,1)], []),
]
AUX = {1610612736001: (14, [(2,32),(3,1),(5,3)]),
       46004029: (2, [(2,2),(3,1),(7,1),(257,1),(2131,1)])}


def small_prime(q):
    assert q >= 2 and all(q % d for d in range(2, isqrt(q)+1))


def lucas(q, g, factors):
    assert 1 < g < q and prod(p**e for p, e in factors) == q-1
    assert len(set(p for p, _ in factors)) == len(factors)
    assert pow(g, q-1, q) == 1
    for p, e in factors:
        small_prime(p)
        assert e >= 1 and pow(g, (q-1)//p, q) != 1


def main():
    rows = []
    for k, q, g, factors, chain in DATA:
        lucas(q, g, factors)
        assert pow(53, 2**k, q) == q-1
        prev = q
        for child in chain:
            assert prev not in (2, 53) and (prev+1) % child == 0
            if child in AUX:
                lucas(child, *AUX[child])
            else:
                small_prime(child)
            prev = child
        assert prev not in (2,3,5,53) and (prev % 3 != 1 or prev % 5 == 4)
        rows.append(dict(k=k, seed_prime=q, forced_chain=chain,
                         terminal_residue_mod_3=prev%3, terminal_residue_mod_5=prev%5))
    print(json.dumps(dict(source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(), rows=rows),indent=2))


if __name__ == '__main__':
    main()
