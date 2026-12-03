"""Necessary modular restrictions on d,J for q<p<r, q>=1024."""
from itertools import product
from math import gcd

def residue_pairs(m, three_divides_k):
    units = [z for z in range(m) if gcd(z, m) == 1]
    qs = [q for q in units if (q-1) % gcd(m, 12) == 0]
    ks = [k for k in range(m) if (m % 2 or k % 2)
          and (m % 3 or (k % 3 == 0) == three_divides_k)]
    pairs = set()
    for k, p, q, r in product(ks, units, qs, units):
        F = 1+p+p*p+p**3+p**4
        H = 1+r+r*r
        if (k*F*H*sum(q**i for i in range(10))-(k+1)*q**9*p**4*r*r-(k-1)) % m:
            continue
        A, B = (k+1)*(q-1), k*q
        ell = (q-k-1)*p-A
        d = A*(p-1)-ell*r
        J = B*H*p-A*r*r*(p-1)
        pairs.add((d % m,J % m))
    return pairs

def main():
    for divides, target in ((True,99),(False,35)):
        moduli = (9,16,5,11)
        allowed = {m:residue_pairs(m,divides) for m in moduli}
        first = []
        for t in range(1,target+1):
            for d in range(1,t+1):
                if t%d:
                    continue
                J=t//d
                if all((d%m,J%m) in pairs for m,pairs in allowed.items()):
                    first.append((d,J))
            if first:
                break
        print('3 divides k:',divides,'counts:',[len(allowed[m]) for m in moduli],
              'first product:',t,'ordered pairs:',first)
        assert t==target and first

if __name__=='__main__':
    main()
