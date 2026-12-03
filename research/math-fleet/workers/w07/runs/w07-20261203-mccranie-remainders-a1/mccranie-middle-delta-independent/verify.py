"""Check finite defect-pair exclusions against the original hyperperfect equation."""

from itertools import product
from math import gcd

MODULI = (5, 9, 11, 16)


def residue_pairs(m):
    values = range(m)
    k_values = [k for k in values if gcd(k, gcd(m, 6)) == 1]
    p_values = [p for p in values if gcd(p, m) == 1 or (m == 11 and p == 0)]
    q_values = [q for q in values if gcd(q, m) == 1 and (q-1) % gcd(12, m) == 0]
    r_values = [r for r in values if gcd(r, m) == 1]
    out = set()
    for k, p, q, r in product(k_values, p_values, q_values, r_values):
        F = sum(p**i for i in range(5))
        H = r*r + r + 1
        M = p**4 * r**2
        sigma_n = F * H * sum(q**i for i in range(10))
        if (k*sigma_n - (k+1)*q**9*M - (k-1)) % m:
            continue
        A = (k+1)*(q-1)
        B = k*q
        g = B*F*H - A*M
        G = B*F*r - A*p**4*(r-1)
        out.add((g % m, G % m))
    return out


def main():
    residues = {m: residue_pairs(m) for m in MODULI}
    rejected = 0
    for t in range(11, 107, 12):
        for g in range(1, t+1):
            if t % g:
                continue
            G = t//g
            blockers = [m for m in MODULI if (g % m, G % m) not in residues[m]]
            assert blockers, (g, G)
            print(f'{g:2} {G:2}  excluded modulo', ','.join(map(str, blockers)))
            rejected += 1
    assert rejected == 20
    assert all((1 % m, 107 % m) in residues[m] for m in MODULI)
    print('20 ordered pairs excluded. (1,107) survives the four independent tests.')


if __name__ == '__main__':
    main()
