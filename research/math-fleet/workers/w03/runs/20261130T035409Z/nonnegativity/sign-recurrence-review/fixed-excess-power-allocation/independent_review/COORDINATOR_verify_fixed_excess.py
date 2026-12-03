#!/usr/bin/env python3
"""Independent exact bindings and the two declared local fixtures only.

Uses closed squarefree incidence factors, with the gcd-one vanishing
argument, rather than importing the author's prime-power enumerator.
The symbolic uniform theorem is reviewed separately, not inferred here.
"""
from collections import Counter
from fractions import Fraction
from functools import reduce
from math import factorial, gcd, prod
from pathlib import Path
import hashlib
import json

HERE = Path(__file__).resolve().parent
PACKET = HERE.parent
ANCHOR = HERE.parents[2]
REPORT_SHA = "75f386ca801e965fff764314a29a01d60490639bb8924656c0a431d7725cba77"
MANIFEST_SHA = "cc08f8c5dbdf93d6b22350d5c39c7851c83aaeb15c9bab0f9e6df1c087711c0b"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def input_path(relative):
    ordinary = ANCHOR / relative
    if ordinary.is_file():
        return ordinary
    if relative.startswith("nonnegativity-research/"):
        canonical = ANCHOR / relative.removeprefix("nonnegativity-research/")
        if canonical.is_file():
            return canonical
    raise AssertionError("Exact input is absent: " + relative)


def factors(n):
    answer = set()
    d = 2
    while d * d <= n:
        if n % d == 0:
            answer.add(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        answer.add(n)
    return answer


def j_factor(prime, count):
    return Fraction(prime + (-1) ** count * (prime - 1) ** count, prime + 1)


def squarefree_moment(parts):
    assert len(parts) % 2 == 0 and all(x > 0 for x in parts)
    # Every unlisted prime has count zero and normalized factor exactly 1.
    active = set().union(*(factors(x) for x in parts))
    assert all(p <= sum(parts) for p in active)
    return prod((j_factor(p, sum(x % p == 0 for x in parts)) for p in active), start=Fraction(1))


def z(parts):
    return prod(x ** count * factorial(count) for x, count in Counter(parts).items())


def recover(parts, p):
    non_p = sorted(x for x in parts if x % p)
    assert len(non_p) == 2
    b = gcd(non_p[0], non_p[1])
    a = non_p[0] // b
    assert a < p - a and non_p == [b * a, b * (p - a)]
    rest = list(parts)
    for x in (b * a, b * (p - a), p * a, p * (p - a)):
        rest.remove(x)
    assert all(x % p == 0 for x in rest)
    return tuple(sorted([1, b] + [x // p for x in rest])), b, a


def main():
    raw_manifest = (PACKET / "MANIFEST.json").read_bytes()
    assert digest(raw_manifest) == MANIFEST_SHA
    manifest = json.loads(raw_manifest)
    assert manifest["repository"] == "tharunekam/open-math-agents"
    bindings = []
    for row in manifest["files"]:
        data = (PACKET / row["path"]).read_bytes()
        assert len(data) == row["bytes"] and digest(data) == row["sha256"]
        assert blob(data) == row["git_blob_sha1"]
        bindings.append({"path": row["path"], "bytes": len(data), "sha256": digest(data), "git_blob_sha1": blob(data)})
    report = (PACKET / "FIXED_EXCESS_POWER_ALLOCATION.md").read_bytes()
    assert digest(report) == REPORT_SHA
    inputs = []
    for row in manifest["inputs"]:
        data = input_path(row["workspace_relative_path"]).read_bytes()
        assert len(data) == row["bytes"] and digest(data) == row["sha256"]
        inputs.append({**row, "git_blob_sha1": blob(data)})

    recorded = json.loads((PACKET / "GENERIC_SPLIT_FIXTURES.json").read_bytes())["fixtures"]
    expected = [
        ((1, 1, 2, 3), 1, 6, Fraction(1, 12), -Fraction(4461035, 1344), -Fraction(215, 8)),
        ((1, 2, 2, 2), 2, 5, Fraction(1, 3), Fraction(20749, 12), Fraction(7, 2)),
    ]
    p, q = 13, 19
    results = []
    for i, (mu, b, a, mu_value, donor_value, moment_ratio) in enumerate(expected):
        nu = list(mu)
        nu.remove(1)
        multiplicity = nu.count(b)
        source = tuple(sorted([p * p] + [p * x for x in nu]))
        rest = nu.copy()
        rest.remove(b)
        donor = tuple(sorted([p * a, p * (p - a), b * a, b * (p - a)] + [p * x for x in rest]))
        assert sum(source) == sum(donor) == p * q
        assert len(donor) == len(source) + 2
        assert reduce(gcd, donor) == 1 and reduce(gcd, mu) == 1
        # Gcd one kills every nonsquarefree local term at the actual cutoff.
        assert squarefree_moment(mu) == mu_value
        donor_moment = squarefree_moment(donor)
        source_moment = squarefree_moment(source)
        assert donor_moment == donor_value
        assert donor_moment / source_moment == moment_ratio
        assert source_moment == mu_value * Fraction(p + (p - 1) ** len(mu), p + 1)
        assert recover(donor, p) == (mu, b, a)
        denominator_ratio = Fraction(z(source), z(donor))
        assert denominator_ratio == Fraction(p * multiplicity, b * a * a * (p - a) ** 2)
        contribution_ratio = moment_ratio * denominator_ratio
        beta = mu_value / z(nu)
        loss = beta / (p + 1) ** 2
        squarefree_source = source_moment / z(source)
        # The only surviving extra branch is at p^2; the exact local
        # Ramanujan product is -(p-1)*p^(s-1)/(p+1) after normalization.
        power_change = -mu_value * Fraction((p - 1) * p ** (len(mu) - 1), p + 1) / z(source)
        assert power_change == -(1 - Fraction(1, p * p)) * loss
        assert squarefree_source + power_change < 0
        row = recorded[i]
        assert row["mu"] == list(mu) and row["source"] == list(source) and row["donor"] == list(donor)
        assert Fraction(row["mu_moment"]) == mu_value
        assert Fraction(row["donor_actual_moment"]) == donor_value
        if i == 1:
            assert contribution_ratio == Fraction(273, 6400)
            assert denominator_ratio == Fraction(39, 3200)
            assert a % 3 == (2 * p) % 3
        else:
            assert a % 3 != (2 * p) % 3
            assert j_factor(3, 3) / j_factor(3, 1) == -5
        results.append({"case": row["case"], "mu": list(mu), "donor": list(donor),
                        "mu_actual_moment": str(mu_value), "donor_actual_moment": str(donor_value),
                        "moment_ratio_to_squarefree_source": str(moment_ratio),
                        "denominator_ratio": str(denominator_ratio),
                        "contribution_ratio": str(contribution_ratio),
                        "recovery": {"mu": list(mu), "b": b, "a": a},
                        "source_power_change_identity": True})
    result = {
        "verdict": "PASS", "repository": "tharunekam/open-math-agents",
        "source_sha256": REPORT_SHA, "manifest_sha256": MANIFEST_SHA,
        "author_bindings": bindings, "input_bindings": inputs, "fixtures": results,
        "method": "Independent closed incidence products; gcd-one vanishing; exact unlabelled denominators",
        "author_checker_imported_or_executed": False,
        "scope": "Two declared local fixtures and immutable bindings; symbolic theorem reviewed separately",
        "uniform_theorem_inferred_from_fixtures": False, "threshold_materialized": False,
        "coefficient_scan": False, "lean_claim": False, "remote_writes": False,
    }
    print(json.dumps(result, indent=2) + "\n", end="")


if __name__ == "__main__":
    main()
