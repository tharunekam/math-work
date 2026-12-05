"""Check the q-adic residues, lifting controls and the first possible ordinary supplier."""
from math import gcd, isqrt, prod
import json

Q = 970157363036161
K = 1 << 23
ORDER_TWO = 30317417594880


def prime_small(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def lucas(p, g, factors, certified=()):
    assert p-1 == prod(s**a for s, a in factors)
    assert all(s in certified or prime_small(s) for s, a in factors)
    assert pow(g, p-1, p) == 1
    assert all(gcd(pow(g, (p-1)//s, p)-1, p) == 1 for s, a in factors)


def valuation_case(base, exponent, sign, expected):
    """Confirm the exact valuation without constructing the full integer."""
    modulus = Q ** (expected + 1)
    residue = (pow(base, exponent, modulus) + sign) % modulus
    assert residue % (Q**expected) == 0 and residue != 0


def check():
    lucas(Q, 14, [(2,24),(3,1),(5,1),(13,2),(22811,1)])
    r53 = pow(53, K, Q*Q)
    r2 = pow(2, Q-1, Q*Q)
    assert r53 == 252783321508631970833229516182
    assert r2 == 172124909739619988396262886842
    assert 1 <= (r53+1)//Q < Q and (r53+1) % Q == 0
    assert 1 <= (r2-1)//Q < Q and (r2-1) % Q == 0
    assert pow(2,ORDER_TWO,Q)==1
    assert all(pow(2,ORDER_TWO//p,Q)!=1 for p in (2,3,5,13,22811))
    assert ORDER_TWO == 2**19*3*5*13**2*22811
    assert pow(2,ORDER_TWO//2,Q)==Q-1
    controls=0
    for k in range(9):
        for t in range(1,80,2):
            valuation_case(53,K*t*Q**k,1,1+k)
            valuation_case(2,(ORDER_TWO//2)*t*Q**k,1,1+k)
            valuation_case(2,(Q-1)*t*Q**k,-1,1+k)
            controls+=3
    certified = set()
    for p, g, factors in (
        (63929, 3, [(2,3),(61,1),(131,1)]),
        (8595607, 3, [(2,1),(3,1),(23,1),(199,1),(313,1)]),
        (1839459899, 2, [(2,1),(107,1),(8595607,1)]),
        (8*Q-1, 3, [(2,1),(3,1),(11,1),(63929,1),(1839459899,1)]),
    ):
        lucas(p,g,factors,certified)
        certified.add(p)
    assert pow(53,2*K,Q)==1 and pow(53,K,Q)==Q-1
    lower = []
    for i, small_factor in enumerate((12289,3,5),start=1):
        n=2*i*Q-1
        assert 1 < small_factor < n and n%small_factor==0
        lower.append([n,small_factor])
    return {
        'secondary_prime':Q,'primary_power':K,'primary_residue_mod_q_squared':r53,
        'fermat_residue_mod_q_squared':r2,'ord_q_of_two':ORDER_TWO,
        'ord_q_of_53':2*K,'prime_power_controls':controls,
        'composite_ordinary_candidates':lower,'min_possible_ordinary_supplier':8*Q-1,
    }


if __name__=='__main__':
    print(json.dumps(check(),indent=2))
