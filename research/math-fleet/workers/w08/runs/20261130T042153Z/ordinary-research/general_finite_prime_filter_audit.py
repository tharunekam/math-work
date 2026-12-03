"""Focused arithmetic checks for the general fixed-finite-prime theorem.

These are deterministic constructions, not a search for endpoints. Legendre
factorial sums independently check the carry-count identities. The universal
proof is in GENERAL_FINITE_PRIME_FILTER_SHARPNESS.md, not in this finite audit.
"""

from hashlib import sha256
from math import gcd
from pathlib import Path
import json


def vp(n, p):
    assert n > 0
    e = 0
    while n % p == 0:
        e += 1
        n //= p
    return e


def factorial_vp(n, p):
    e = 0
    while n:
        n //= p
        e += n
    return e


def central_vp(n, p):
    return factorial_vp(2 * n, p) - 2 * factorial_vp(n, p)


def floor_log(n, p):
    d = 0
    while n >= p:
        n //= p
        d += 1
    return d


def multiplicative_period(p, modulus):
    assert modulus >= 2 and gcd(p, modulus) == 1
    t, residue = 1, p % modulus
    while residue != 1:
        residue = residue * p % modulus
        t += 1
    return t


def inject(n, p, d, modulus, residue):
    assert 0 < n < p ** d and gcd(p, modulus) == 1
    if modulus == 1:
        return n, {"penalty": 0, "scale_exponent": 0, "period": 0}
    t = multiplicative_period(p, modulus)
    if p == 2:
        assert t >= 2
        delta = modulus - 1
        target = ((residue - (2 ** delta) * n)
                  * pow(pow(2, d + delta, modulus), -1, modulus)) % modulus
        u = (target - delta) % modulus
        block = sum(2 ** (t * i + 1) for i in range(u))
        block += sum(2 ** (t * i) for i in range(u, delta))
        assert block.bit_count() == delta
        assert block < 2 ** (t * delta)
        assert block % modulus == (delta + u) % modulus
        result = (2 ** delta) * n + 2 ** (d + delta) * block
        penalty = (t + 1) * delta
        assert (result // (2 ** delta)) % (2 ** d) == n
        scale = delta
    else:
        rho = ((residue - n)
               * pow(pow(p, d + 1, modulus), -1, modulus)) % modulus
        block = p * sum(p ** (t * i) for i in range(rho))
        penalty = 1 + t * (modulus - 1)
        assert block < p ** penalty and block % p == 0
        assert central_vp(block, p) == 0
        assert vp(2 * block + 1, p) == 0
        result = n + p ** d * block
        assert result % (p ** d) == n
        scale = 0
    assert result % modulus == residue % modulus
    assert result < p ** (d + penalty)
    assert vp(result, p) == vp(n, p) + scale
    assert central_vp(result, p) == central_vp(n, p) + scale
    return result, {"penalty": penalty, "scale_exponent": scale, "period": t}


def check_family(n, width, p):
    e = vp(n, p)
    threshold = 2 * floor_log(width - 1, p) + 1
    assert n >= width and e >= threshold
    assert central_vp(n, p) == e
    window_cost = sum(vp(n - j, p) for j in range(width))
    assert window_cost == e + factorial_vp(width - 1, p)
    assert window_cost > central_vp(n, p)
    for j in range(width):
        assert vp(n - j, p) <= central_vp(n - j, p)
    return {"valuation": e, "window_cost": window_cost}


def forcing_exponent(width, p):
    return max(2 * floor_log(width, p) + 1, factorial_vp(width, p))


def check_forcing(n, width, p):
    a = forcing_exponent(width, p)
    assert n >= width and (n + 1) % (p ** a) == 0
    for j in range(width):
        assert vp(n - j, p) == vp(j + 1, p)
        assert vp(n - j, p) <= central_vp(n - j, p)
    cost = sum(vp(n - j, p) for j in range(width))
    assert cost == factorial_vp(width, p)
    assert cost <= central_vp(n, p)


def audit():
    records = []
    # The p=3, M=2, T=1 cases test the new forced-zero units digit.
    for p, width, moduli in ((2, 3, (1, 3, 5)),
                             (3, 4, (1, 2, 5)),
                             (5, 6, (1, 2, 3))):
        threshold = 2 * floor_log(width - 1, p) + 1
        d = 2 * (threshold + 1)
        for e in (threshold, threshold + 1):
            n = p ** e * (p ** e - 1)
            check_family(n, width, p)
            for modulus in moduli:
                for residue in range(modulus):
                    result, details = inject(n, p, d, modulus, residue)
                    local = check_family(result, width, p)
                    records.append({"prime": p, "width": width,
                                    "modulus": modulus, "residue": residue,
                                    "input_valuation": e, **details, **local})

    forcing_cases = 0
    for width in (3, 4, 19):
        for p in (2, 3, 5, 23):
            a = forcing_exponent(width, p)
            for multiplier in (1, 2):
                n = multiplier * p ** a - 1
                check_forcing(n, width, p)
                forcing_cases += 1

    full_records = []
    for width, p, selected in ((3, 2, (2, 3)), (4, 3, (2, 3, 5))):
        e = 2 * floor_log(width - 1, p) + 1
        n = p ** e * (p ** e - 1)
        modulus = 1
        for r in selected:
            if r != p:
                modulus *= r ** forcing_exponent(width, r)
        result, details = inject(n, p, 2 * e, modulus, modulus - 1)
        local = check_family(result, width, p)
        for r in selected:
            if r != p:
                check_forcing(result, width, r)
        full_records.append({"width": width, "prime": p,
                             "selected_primes": selected, "modulus": modulus,
                             "endpoint_binary_length": result.bit_length(),
                             **details, **local})

    example, _ = inject(56, 2, 6, 3, 2)
    assert example == 1760
    assert example // 32 == 55 and central_vp(example, 2) == 5
    check_family(example, 3, 2)
    here = Path(__file__).resolve().parent
    note = here / "GENERAL_FINITE_PRIME_FILTER_SHARPNESS.md"
    return {
        "status": "PASS",
        "scope": "Focused deterministic constructions only; no universal or Lean claim from this audit.",
        "note_sha256": sha256(note.read_bytes()).hexdigest(),
        "script_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "progression_injection_cases": len(records),
        "deep_residue_endpoint_cases": forcing_cases,
        "assembled_finite_prime_cases": len(full_records),
        "progression_records": records,
        "assembled_records": full_records,
        "binary_example": {"input": 56, "output": example, "modulus": 3,
                           "residue": 2, "output_valuation": 5,
                           "output_window_cost": 6},
    }


if __name__ == "__main__":
    data = audit()
    target = Path(__file__).with_name("GENERAL_FINITE_PRIME_FILTER_FOCUSED_AUDIT.json")
    target.write_text(json.dumps(data, indent=2) + "\n")
    print(json.dumps({key: value for key, value in data.items()
                      if key not in ("progression_records", "assembled_records")}, indent=2))
