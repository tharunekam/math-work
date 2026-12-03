"""Check auxiliary residue pairs for the middle-order exponent-nine branch."""
from itertools import product
from math import gcd


def admissible_pairs(modulus):
    allowed = set()
    for k, p, q, r in product(range(modulus), repeat=4):
        if (k - 1) % gcd(modulus, 2) or (q - 1) % gcd(modulus, 12):
            continue
        if modulus % 3 == 0 and k % 3 == 0:  # This certificate assumes 3∤k.
            continue
        if gcd(q * r, modulus) != 1:
            continue
        if modulus != 11 and gcd(p, modulus) != 1:
            continue
        # Here p=11 is possible, while q and r are always at least 13.
        F = sum(p**j for j in range(5))
        P = k * q * F
        Q = (k + 1) * (q - 1) * p**4
        g = (P * (r*r + r + 1) - Q * r*r) % modulus
        G = (Q - (Q - P) * r) % modulus
        sigma_q = sum(q**j for j in range(10))
        if (g * sigma_q - (k + 1) * p**4 * r*r - (k - 1) * q) % modulus == 0:
            allowed.add((g, G))
    return allowed


def main():
    moduli = (9, 16, 5, 11)
    allowed = {m: admissible_pairs(m) for m in moduli}
    assert [len(allowed[m]) for m in moduli] == [12, 16, 9, 119]
    for s in range(11, 107, 12):
        witnesses = []
        for g in range(1, s + 1):
            if s % g:
                continue
            G = s // g
            blocking = [m for m in moduli if (g % m, G % m) not in allowed[m]]
            assert blocking, (s, g, G)
            witnesses.append((g, G, blocking[0]))
        print(s, witnesses)
    assert all((1 % m, 107 % m) in allowed[m] for m in moduli)
    print('3∤k: all products below 107 excluded; (1,107) passes these four residue tests.')


if __name__ == '__main__':
    main()
