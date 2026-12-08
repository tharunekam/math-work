"""Evaluate Erdos132.New.bigN at its fixed two-rare parameter, using exact integers."""
from decimal import Decimal
from hashlib import sha256
from json import dumps


def cutoff():
    k = 2
    c1, c2 = 16 * 758**3, 96**3
    alpha = 4 * k * (2*k - 1)
    kappa = 10**7 * alpha**2
    j = 2*kappa + 2
    q = (kappa*j)**2
    g = 4*q**2*j
    beta = 6*alpha*g
    K = 10**6*beta
    m = 1600*K**2 + 1
    h = 6000**3 * 2**68 * K**24 * m**34
    base = max(2*j**2, 4096*q**19*j, c2*kappa**3*g**4, 100*h*beta)
    block = base + 2 - base % 2
    f = 2*block**6
    xi = max(10**5*alpha*block*f, 8*10**8*K*beta)
    t = xi+1
    entries = [2*(k-1)**2+3, 3840**3*t**10+4*t*(k-1), c1*xi**4,
               4*xi+1, 3*10**6*alpha*block*f**4+1]
    assert entries[1] > max(entries[:1]+entries[2:])
    return max(entries) + 3+2*2**2


if __name__ == "__main__":
    n = cutoff()
    digits = str(Decimal(n))
    assert len(digits) == 648342 and digits.isascii() and digits.isdigit()
    assert n % 1000000007 == 172134605
    print(dumps({"definition": "bigN 2 (16*758^3) (96^3) + 11",
                 "decimal_digits": len(digits), "first_40": digits[:40],
                 "last_40": digits[-40:], "sha256_decimal_ascii": sha256(digits.encode()).hexdigest(),
                 "residue_mod_1000000007": n % 1000000007}, indent=2))
