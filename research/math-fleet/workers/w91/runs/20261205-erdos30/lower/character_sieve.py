#!/usr/bin/env python3
"""Replay the ordinary character-sieve bounds using only exact integer arithmetic."""

import argparse
from array import array
from fractions import Fraction
from hashlib import sha256
from json import dumps, loads
from math import isqrt, prod
from pathlib import Path

SMALL_PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43)


def parameters(primes, k):
    prefix, tail = primes[:k], primes[k:]
    e = prod(prefix)
    theta_num = prod(p - 1 for p in prefix)
    D = prod(tail)
    delta_num = D - sum(D // p for p in tail)
    return e, theta_num, D, delta_num, len(tail)


def passes(q, pars, k, genus, boundary):
    """Strict positivity of the refined signed estimate; boundary denotes rational punctures."""
    e, theta_num, D, delta_num, s = pars
    if delta_num <= 0:
        return False
    mass_num = (1 << k) * ((s - 1) * D + 2 * delta_num)
    a = theta_num * delta_num * (q + 1 - boundary) - 16 * e * D
    b = theta_num * ((2 * genus + 3) * mass_num - 3 * delta_num)
    assert b >= 0
    return a > 0 and a * a > q * b * b


def coarse_passes(q, pars, k):
    e, theta_num, D, delta_num, s = pars
    if delta_num <= 0:
        return False
    a = theta_num * delta_num * q - 16 * e * D
    b = 9 * theta_num * (1 << k) * ((s - 1) * D + 2 * delta_num)
    return a > 0 and a * a > q * b * b


def ceil_fraction(x):
    return -(-x.numerator // x.denominator)


def cutoff_rows():
    rows = []
    for w in range(1, 15):
        primes = SMALL_PRIMES[:w]
        k = min(w, 2)
        pars = parameters(primes, k)
        e, theta_num, D, nd, s = pars
        assert nd > 0
        delta = Fraction(nd, D)
        root_bound = 9 * (1 << k) * ((s - 1) / delta + 2) + 2
        rounded = ceil_fraction(root_bound) ** 2
        hi = rounded
        lo = 0
        while lo + 1 < hi:
            mid = (lo + hi) // 2
            if passes(mid, pars, k, 3, 3):
                hi = mid
            else:
                lo = mid
        assert passes(hi, pars, k, 3, 3)
        assert not passes(hi - 1, pars, k, 3, 3)
        rows.append({"w": w, "k": k, "rounded": rounded, "ceil_root_squared": ceil_fraction(root_bound**2),
                     "strict_refined": hi, "primorial": prod(primes)})
    assert rows[11]["rounded"] ** 2 < rows[11]["primorial"]
    assert 41 > 16
    return rows


def prime_factor_table(limit):
    spf = array("I", range(limit + 1))
    for p in range(2, isqrt(limit) + 1):
        if spf[p] == p:
            for n in range(p * p, limit + 1, p):
                if spf[n] == n:
                    spf[n] = p
    return spf


def factor_set(n, spf):
    factors = set()
    while n > 1:
        p = spf[n]
        factors.add(p)
        while n % p == 0:
            n //= p
    return factors


def summary(residual):
    residual.sort()
    primes = [q for q, a in residual if a == 1]
    extensions = [q for q, a in residual if a > 1]
    data = "".join(f"{q} {a}\n" for q, a in residual).encode("ascii")
    return {"residual": len(residual), "primes": len(primes), "extensions": len(extensions),
            "largest_prime": max(primes, default=None), "largest_extension": max(extensions, default=None),
            "rows_sha256": sha256(data).hexdigest()}, data


def execute(limit):
    spf = prime_factor_table(limit)
    unresolved = []
    coarse = []
    checked = [0, 0]
    for p in range(2, limit):
        if spf[p] != p:
            continue
        q, exponent = p, 1
        while q < limit:
            if q >= 5:
                checked[int(exponent > 1)] += 1
                primes = sorted(factor_set(q - 1, spf) | factor_set(q + 1, spf))
                genus = 2 if p == 3 else 3
                boundary = 3 if q % 3 == 2 else 1
                pars = [parameters(primes, k) for k in range(len(primes) + 1)]
                if not any(passes(q, v, k, genus, boundary) for k, v in enumerate(pars)):
                    unresolved.append((q, exponent))
                if not any(coarse_passes(q, v, k) for k, v in enumerate(pars)):
                    coarse.append((q, exponent))
            q *= p
            exponent += 1
    assert set(unresolved) <= set(coarse)
    refined_summary, data = summary(unresolved)
    coarse_summary, _ = summary(coarse)
    return {"limit_exclusive": limit, "tested_primes": checked[0], "tested_extensions": checked[1],
            "tested": sum(checked), "coarse": coarse_summary, "refined": refined_summary}, data


def audit_archive(data, prime_file, extension_file):
    prime_bytes = prime_file.read_bytes()
    extension_bytes = extension_file.read_bytes()
    prior_primes = {int(x) for x in prime_bytes.splitlines()}
    prior_extensions = {(q, a) for q, p, a in loads(extension_bytes) if p**a == q}
    rows = [(int(q), int(a)) for q, a in (line.split() for line in data.splitlines())]
    missing = [(q, a) for q, a in rows
               if (q not in prior_primes if a == 1 else (q, a) not in prior_extensions)]
    if missing:
        raise ValueError(f"{len(missing)} residuals absent from supplied archives, first {missing[:5]}")
    return {"prior_primes": len(prior_primes), "prior_extensions": len(prior_extensions),
            "prior_primes_sha256": sha256(prime_bytes).hexdigest(),
            "prior_extensions_sha256": sha256(extension_bytes).hexdigest(),
            "matched": len(rows), "missing": 0}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, help="override exclusive residual-enumeration limit")
    parser.add_argument("--emit", type=Path, help="write sorted refined residual rows as 'q exponent'")
    parser.add_argument("--legacy-primes", type=Path, help="compare emitted rows with the W91 prime list")
    parser.add_argument("--legacy-extensions", type=Path, help="compare emitted rows with W91 [q,p,a] triples")
    args = parser.parse_args()
    if (args.legacy_primes is None) != (args.legacy_extensions is None):
        parser.error("supply both legacy inventories or omit both")
    rows = cutoff_rows()
    cutoff = max(row["strict_refined"] for row in rows[:11])
    assert rows[11]["rounded"] ** 2 < rows[11]["primorial"]
    if args.limit is not None and args.limit < 5:
        parser.error("--limit must be at least 5")
    stats, data = execute(args.limit if args.limit is not None else cutoff)
    if args.legacy_primes is not None:
        stats["archive_match"] = audit_archive(data, args.legacy_primes, args.legacy_extensions)
    if args.emit is not None:
        args.emit.write_bytes(data)
    print(dumps({"uniform_refined_cutoff": cutoff, "worst_prime_rows": rows, "replay": stats},
                indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
