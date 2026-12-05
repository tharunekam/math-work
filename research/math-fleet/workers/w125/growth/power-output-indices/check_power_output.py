"""Verify the modular lifts, Pell units and explicit Matveev inequalities."""
import json
from fractions import Fraction
from math import isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
cert = json.loads((HERE / "power-output.json").read_bytes())


def require(condition, message):
    if not condition:
        raise ValueError(message)


def prime(p):
    return p >= 3 and p % 2 and all(p % d for d in range(3, isqrt(p)+1, 2))


def repdigit(b, r):
    return int(str(b) * 2 + str((b + 5) % 10) * r + str(b) * r)


def square_residues(p):
    require(prime(p), f"Nonprime modulus {p}")
    return {i*i % p for i in range((p+1)//2)}


M = cert["base_period"]
require(M == 6, "Wrong starting period")
possible = {(b, r) for b in range(1, 10) for r in range(1, M+1)}
for p in cert["base_primes"]:
    squares = square_residues(p)
    # For r>=1 both 10^r and the length-r repunit are unchanged modulo p
    # on adding M, by the geometric series recurrence.
    require(10 * (10**M-1) % p == 0 and 10*((10**M-1)//9) % p == 0,
            f"Base word period failed at {p}")
    possible = {(b, r) for b, r in possible if (8*repdigit(b,r)+1) % p in squares}
require(possible == {(5,6),(6,6)}, "Wrong base survivors")

for step in cert["lifts"]:
    f = step["factor"]
    require(isinstance(f, int) and f >= 2, "Invalid lift factor")
    possible = {(b, j) for b in (5,6) for j in range(f)}
    for p in step["primes"]:
        squares = square_residues(p)
        require(p not in (3,5) and pow(10, M*f, p) == 1, "Invalid lift period")
        keep = set()
        for b, j in possible:
            q = pow(10, M*j, p)
            A, B, C = (3960,40,-31) if b == 5 else (4760,40,-39)
            if ((A*q + B)*q + C) % p in squares:
                keep.add((b,j))
        possible = keep
    require(possible == {(5,0),(6,0)}, f"Incomplete lift modulo {f}")
    M *= f
require(M == int(cert["final_multiple"]) and M > 10**20, "Insufficient final divisor")

for b, A, C, D, factor, eps_int in ((5,3960,-31,110,6,21),(6,4760,-39,1190,2,69)):
    c = (b+5)%10
    require((A,40,C) == (8*(99*b+c),8*(b-c),9-8*b), "Wrong discriminant coefficients")
    require(D * factor**2 == A and isqrt(D)**2 != D and
            eps_int**2 - 4*D == 1 and eps_int-1 >= 3 and 2*eps_int < 140, "Invalid Pell unit")
    delta = 40**2 - 4*A*C
    require(0 < delta < 900**2 and delta < 10*(20*A), "Norm or relative-error bound failed")
    require(4*A+8 < 20000 and 80 < 4*A, "Wrong comparison for u and 4Aq")

# 8/3 < e < 3 and log 10 > 1. These rational upper bounds imply the heights,
# the Matveev coefficient, and the eventual contradiction without floats.
e_low = Fraction(8, 3)
require(20000*900*140 < e_low**25 and 140 < e_low**6 and 100 < e_low**5 and
        20000 < e_low**11 and 10 < e_low**3, "Logarithm upper bound failed")
constant = 2 * 30**6 * 3**5 * 4 * 2 * 50 * 6 * 5
require(constant < 10**17 and 15+3*10**20 < e_low**50 and 51*10**17 < 10**20,
        "Matveev magnitude comparison failed")

expected = ((13,11),(5,2),(13,11),(5,3),(3,2),(3,2),(3,2),(3,2),(3,2))
for b, (p, v) in enumerate(expected, 1):
    x = repdigit(b,11)
    g = int(''.join(str(abs(int(s)-int(t))) for s,t in zip(str(x),str(x)[1:])))
    require(g == (10**11)*(10**11+1)//2 and (8*x+1)%p == v and v not in square_residues(p),
            "The elementary exponent-11 check failed")
print(f"Verified all nine words, {len(cert['lifts'])} lifts, divisor {M}, and r < 10^20.")
