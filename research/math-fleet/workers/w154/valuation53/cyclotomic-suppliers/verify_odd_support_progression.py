"""Exhaust the unrestricted s progression using two prime exponents and 30 forms.

The twin-prime exponents are tested by exact Eratosthenes sieving in their
progressions. The primality of s itself is never used.
"""
import argparse
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path


PERIOD = 161280


def primes_to(limit):
    composite = bytearray(limit + 1)
    for p in range(2, isqrt(limit) + 1):
        if not composite[p]:
            composite[p*p::p] = b"\1" * ((limit-p*p)//p + 1)
    return [i for i in range(2, limit+1) if not composite[i]]


def twin_indices(length, primes):
    good = bytearray(b"\1") * (length + 1)
    good[0] = 0
    advance = 2*PERIOD
    for p in primes:
        if p*p > advance*length+1:
            break
        if advance % p == 0:
            continue
        inverse = pow(advance, -1, p)
        for bias in (-1, 1):
            residue = (-bias * inverse) % p
            # Exclude a multiple only at or beyond p*p, so p itself survives.
            start = max(1, (p*p-bias+advance-1)//advance)
            start += (residue-start) % p
            if start <= length:
                good[start::p] = bytes((length-start)//p+1)
    return [i for i, hit in enumerate(good) if hit]


def form_roots(p):
    roots = {}
    for index in range(1,31):
        if index == 1:
            value = 2
        elif index == 2:
            value = 3
        else:
            value = 1 - pow(pow(2, index-2, p), -1, p)
        roots.setdefault(value % p, index)
    return roots


def check_row(s, form, p):
    if not 1 <= form <= 30 or p < 3 or p.bit_length() >= 2*s:
        raise ValueError(f"invalid factor at s={s}")
    x = pow(4, s, p)
    value = 2*x-1 if form == 1 else 4*x-3 if form == 2 else 1+2**(form-2)*(4*x-1)
    if value % p:
        raise ValueError(f"factor does not divide form {form} at s={s}")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--stop", type=int, default=10**11)
    ap.add_argument("--factor-limit", type=int, default=500000)
    ap.add_argument("--rows", type=Path)
    opts = ap.parse_args()
    if opts.stop <= PERIOD or opts.factor_limit < 3:
        raise ValueError("expected a nonempty positive progression and factor limit at least 3")
    limit = opts.stop // PERIOD  # PERIOD*i-1 < stop iff PERIOD*i <= stop.
    primes = primes_to(max(isqrt(2*opts.stop+1), opts.factor_limit))
    indices = twin_indices(limit, primes)
    unmatched = indices.copy()
    rows = {}
    for p in primes:
        if not unmatched or p > opts.factor_limit:
            break
        if p == 2:
            continue
        # 4X=4^(s+1)=(4^PERIOD)^i in the residue field.
        step = pow(4, PERIOD, p)
        roots = form_roots(p)
        if step == 1 and 1 not in roots:
            continue
        remaining = []
        for i in unmatched:
            form = roots.get(pow(step, i, p))
            if form is None:
                remaining.append(i)
            else:
                s = PERIOD*i-1
                check_row(s, form, p)
                rows[i] = (s, 2*s+1, 2*s+3, form, p)
        unmatched = remaining
    payload = "s\te1\te2\tform\tdivisor\n" + "".join(
        "\t".join(map(str, rows[i]))+"\n" for i in sorted(rows))
    if opts.rows:
        opts.rows.write_text(payload)
    print(json.dumps(dict(stop_exclusive=opts.stop, period=PERIOD, progression_size=limit,
                          twin_exponents=len(indices), certified=len(rows), unclassified=len(unmatched),
                          smallest_unclassified=PERIOD*unmatched[0]-1 if unmatched else None,
                          first_unclassified=[PERIOD*i-1 for i in unmatched[:10]],
                          maximum_factor=max((r[-1] for r in rows.values()), default=None),
                          rows_sha256=sha256(payload.encode()).hexdigest()), indent=2))


if __name__ == "__main__":
    main()
