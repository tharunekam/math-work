#!/usr/bin/env python3
"""Exact, finite certificates for a generic two-exponential prime representation.

No conjecture-specific data or search is built into this module.
A certificate asserts nonexistence of p prime and squarefree t with
    n = p + scale * t,  t = base_a**a + base_b**b,
    a >= min_a, b >= min_b.
A valid certificate uses a proper divisor of p or a nontrivial square divisor
of t for *every* pair for which p >= 2.  No probabilistic prime tests, factor
certificates, or trusted search code are needed by the verifier.
"""
from __future__ import annotations
from dataclasses import dataclass
from math import gcd
from typing import Iterable, Iterator, Mapping
import argparse
import json
import sys


def exact_int(value: object, name: str) -> int:
    # bool is a subclass of int; reject it too.
    if type(value) is not int:
        raise ValueError(f"{name} must be an exact integer")
    return value


@dataclass(frozen=True)
class Problem:
    n: int
    base_a: int
    base_b: int
    scale: int = 1
    min_a: int = 0
    min_b: int = 0

    def __post_init__(self) -> None:
        for k, v in self.__dict__.items():
            exact_int(v, k)
        if self.base_a < 2 or self.base_b < 2 or self.scale < 1:
            raise ValueError("bases must be >= 2 and scale >= 1")
        if self.min_a < 0 or self.min_b < 0 or self.n < 0:
            raise ValueError("n and exponent minima must be nonnegative")

    @property
    def tmax(self) -> int:
        # p prime implies p >= 2.  Always include the exceptional prime 2.
        return (self.n - 2) // self.scale


def powers_upto(base: int, lo: int, bound: int) -> Iterator[tuple[int, int]]:
    """Enumerate all (exponent, power) at/above lo and at/below bound.

    Avoid allocating an enormous base**lo for inadmissible malicious input.
    Exponents satisfying base**a <= bound also satisfy a < bound.bit_length().
    """
    if bound < 1 or lo >= bound.bit_length():
        return
    v = base**lo
    for e in range(lo, bound.bit_length()):
        if v > bound:
            break
        yield e, v
        v *= base


def pairs(problem: Problem) -> Iterator[tuple[int, int, int, int]]:
    """All and only admissible (a,b,t,p), in lexicographic order."""
    m = problem.tmax
    if m < 2:
        return
    aa = list(powers_upto(problem.base_a, problem.min_a, m - 1))
    bb = list(powers_upto(problem.base_b, problem.min_b, m - 1))
    for a, u in aa:
        for b, v in bb:
            t = u + v
            if t > m:
                break
            yield a, b, t, problem.n - problem.scale * t


@dataclass(frozen=True)
class Witness:
    a: int
    b: int
    kind: str
    d: int

    def __post_init__(self) -> None:
        exact_int(self.a, "a")
        exact_int(self.b, "b")
        exact_int(self.d, "d")
        if self.a < 0 or self.b < 0 or self.d < 2:
            raise ValueError("invalid exponent or divisor")
        if self.kind not in ("square", "composite"):
            raise ValueError("kind must be square or composite")


def good_witness(t: int, p: int, kind: str, d: int) -> bool:
    if d < 2:
        return False
    if kind == "square":
        # d need not be prime: any nontrivial square divisor refutes squarefree.
        return t % (d*d) == 0
    if kind == "composite":
        # d=p is NOT evidence of compositeness.  No exception is hidden.
        return 1 < d < p and p % d == 0
    return False


def verify(problem: Problem, witnesses: Iterable[Witness]) -> dict[str, int]:
    """Strict coverage: exact order, no duplicate or extra entries, no gaps."""
    witer = iter(witnesses)
    counts = {"pairs": 0, "square": 0, "composite": 0}
    for a, b, t, p in pairs(problem):
        w = next(witer, None)
        if w is None:
            raise ValueError(f"missing witness for ({a},{b})")
        if (w.a, w.b) != (a,b):
            raise ValueError(f"expected ({a},{b}), got ({w.a},{w.b})")
        if not good_witness(t, p, w.kind, w.d):
            raise ValueError(f"invalid {w.kind} divisor {w.d} for ({a},{b}), t={t}, p={p}")
        counts["pairs"] += 1
        counts[w.kind] += 1
    if next(witer, None) is not None:
        raise ValueError("extra witness outside admissible domain")
    return counts


def propose(problem: Problem, square_divisors: Iterable[int], composite_divisors: Iterable[int]) -> tuple[list[Witness], list[tuple[int,int,int,int]]]:
    """Untrusted producer using caller-supplied divisors (not a target search).

    Returns explicit witnesses plus uncovered pairs. Uncovered means only
    that these divisor sets did not certify the pair; it does NOT mean p prime
    or t squarefree. A partial certificate can never pass verify().
    """
    dsq = sorted(set(exact_int(d,"square divisor") for d in square_divisors))
    dco = sorted(set(exact_int(d,"composite divisor") for d in composite_divisors))
    if any(d < 2 for d in dsq+dco):
        raise ValueError("divisors must be >=2")
    cert: list[Witness] = []
    uncovered: list[tuple[int,int,int,int]] = []
    for a,b,t,p in pairs(problem):
        w = next((Witness(a,b,"square",d) for d in dsq if good_witness(t,p,"square",d)), None)
        if w is None:
            w = next((Witness(a,b,"composite",d) for d in dco if good_witness(t,p,"composite",d)), None)
        if w is None:
            uncovered.append((a,b,t,p))
        else:
            cert.append(w)
    return cert, uncovered


def merge_congruences(r: int, m: int, s: int, k: int) -> tuple[int,int]:
    """Generalized CRT; incompatible congruences raise ValueError."""
    for v in (r,m,s,k):
        exact_int(v,"CRT input")
    if m < 1 or k < 1:
        raise ValueError("CRT moduli must be positive")
    g = gcd(m,k)
    if (s-r) % g:
        raise ValueError("incompatible CRT residues")
    k0 = k//g
    step = 0 if k0 == 1 else (((s-r)//g) * pow(m//g,-1,k0)) % k0
    modulus = m*k0
    return (r+m*step) % modulus, modulus


def combine_congruences(congruences: Iterable[tuple[int,int]]) -> tuple[int,int]:
    r,m = 0,1
    for s,k in congruences:
        r,m = merge_congruences(r,m,s,k)
    return r,m


def power_orbit(base: int, modulus: int) -> tuple[list[int],list[int]]:
    """Exact preperiod and cycle of base**e (mod modulus), starting e=0.

    Does not assume base and modulus are coprime. For example, powers modulo
    a factor of a base can have a nonempty preperiod.
    """
    exact_int(base,"base"); exact_int(modulus,"modulus")
    if base < 2 or modulus < 1:
        raise ValueError("base >= 2 and modulus >= 1 required")
    seen: dict[int,int] = {}
    seq: list[int] = []
    v = 1 % modulus
    while v not in seen:
        seen[v] = len(seq)
        seq.append(v)
        v = v*base % modulus
    i = seen[v]
    return seq[:i],seq[i:]


def load(path: str) -> tuple[Problem,list[Witness]]:
    with open(path, encoding="utf-8") as f:
        obj = json.load(f)
    if not isinstance(obj,dict) or set(obj) != {"problem","witnesses"}:
        raise ValueError("expected exactly problem and witnesses fields")
    if not isinstance(obj["witnesses"],list):
        raise ValueError("witnesses must be a list")
    return Problem(**obj["problem"]), [Witness(**w) for w in obj["witnesses"]]


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate")
    args = parser.parse_args()
    try:
        problem,witnesses=load(args.certificate)
        counts=verify(problem,witnesses)
        print(json.dumps({"accepted": True,**counts},sort_keys=True))
        return 0
    except (ValueError,TypeError,KeyError,OverflowError,OSError) as exc:
        print(json.dumps({"accepted":False,"error":str(exc)}),file=sys.stderr)
        return 1

if __name__=="__main__":
    sys.exit(main())
