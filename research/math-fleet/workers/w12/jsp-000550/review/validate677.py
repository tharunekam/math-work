#!/usr/bin/env python3
"""Independent, exact witness validation for JSP-000550 / Erdos 677.

Acceptance means that the supplied finite witness satisfies the ORIGINAL
equal-length, positive-term, disjoint-interval LCM equality. It does not
certify any universal negative result, nor is this a Lean kernel checker.

The witness path uses only Python integers and an explicit Euclidean gcd;
it neither imports nor trusts the search code. The optional `audit` command
imports the search functions solely to compare them with direct finite
enumerations and to record the exact source under review.
"""

from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
from datetime import datetime, timezone
from pathlib import Path


def gcd_exact(a: int, b: int) -> int:
    a, b = abs(a), abs(b)
    while b:
        a, b = b, a % b
    return a


def product(values) -> int:
    result = 1
    for value in values:
        result *= value
    return result


def lcm_interval(n: int, k: int, trace: bool = False):
    if n < 0 or k <= 0:
        raise ValueError("LCM interval requires n >= 0 and k > 0")
    value = 1
    steps = []
    for term in range(n + 1, n + k + 1):
        previous = value
        common = gcd_exact(previous, term)
        value = (previous // common) * term
        if trace:
            steps.append({"term": str(term), "previous": str(previous),
                          "gcd": str(common), "lcm": str(value)})
    return value, steps


def as_integer(value, field: str) -> int:
    # Decimal strings support arbitrarily large witnesses without JSON floats.
    if isinstance(value, bool):
        raise ValueError(f"{field} must be an integer, not a boolean")
    if isinstance(value, int):
        return value
    if isinstance(value, str):
        if value and (value.isdecimal() or
                      value.startswith("-") and value[1:].isdecimal()):
            return int(value)
    raise ValueError(f"{field} must be an integer or a decimal integer string")


def validate_record(record: dict, trace: bool = False) -> dict:
    errors = []
    try:
        n = as_integer(record["n"], "n")
        m = as_integer(record["m"], "m")
        k = as_integer(record["k"], "k")
        j = as_integer(record.get("right_length", k), "right_length")
    except (KeyError, ValueError) as exc:
        return {"valid_counterexample": False, "errors": [str(exc)]}

    if n < 0 or m < 0:
        errors.append("Both starts must be natural numbers (n,m >= 0).")
    if k <= 0 or j <= 0:
        errors.append("Both interval lengths must be positive.")
    if k != j:
        errors.append("The original problem requires equal interval lengths.")
    if m < n + k:
        errors.append("The intervals must be disjoint in increasing order: m >= n+k.")

    result = {"n": str(n), "m": str(m), "k": k, "right_length": j,
              "scope_conditions_hold": not errors,
              "valid_counterexample": False, "errors": errors}
    if n < 0 or m < 0 or k <= 0 or j <= 0:
        return result

    left, left_trace = lcm_interval(n, k, trace)
    right, right_trace = lcm_interval(m, j, trace)
    result.update(lcm_left=str(left), lcm_right=str(right), lcms_equal=left == right)
    if left != right:
        errors.append("The exact LCMs are different.")
    for field, actual in (("lcm_left", left), ("lcm_right", right)):
        if field in record:
            try:
                if as_integer(record[field], field) != actual:
                    errors.append(f"Supplied {field} does not match recomputation.")
            except ValueError as exc:
                errors.append(str(exc))
    if trace:
        result.update(left_trace=left_trace, right_trace=right_trace)
    result["valid_counterexample"] = not errors
    return result


def check_report(path: Path) -> dict:
    raw = path.read_bytes()
    source = json.loads(raw)
    witnesses = source.get("counterexamples", [])
    checked = [validate_record(record, trace=True) for record in witnesses]
    return {"path": str(path.resolve()), "sha256": hashlib.sha256(raw).hexdigest(),
            "claimed_counterexamples": len(witnesses), "witnesses": checked,
            "accepted_counterexamples": sum(r["valid_counterexample"] for r in checked),
            "empty_list_is_not_a_negative_proof": True}


def load_search(path: Path):
    spec = importlib.util.spec_from_file_location("search_under_audit", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def do_audit(search_path: Path, reports: list[Path]) -> dict:
    search = load_search(search_path)
    source_hash_before = hashlib.sha256(search_path.read_bytes()).hexdigest()
    controls = []
    for n, k, m, j, expected in (
        (4, 3, 13, 2, 210), (3, 4, 19, 2, 420),
        (8, 4, 43, 2, 1980), (153, 3, 1363, 2, 1861860),
        (2, 3, 3, 3, 60),
    ):
        checked = validate_record(dict(n=n, k=k, m=m, right_length=j))
        assert checked["lcms_equal"] and int(checked["lcm_left"]) == expected
        assert not checked["valid_counterexample"]
        controls.append(checked)
    for record in (dict(n=0, m=1, k=0), dict(n=-1, m=5, k=3),
                   dict(n=True, m=5, k=3), dict(n=0, m=1, k=1),
                   dict(n=2, m=3, k=3, lcm_left="61")):
        checked = validate_record(record)
        assert not checked["valid_counterexample"]
        controls.append(checked)

    expected_five = [(1, 2), (1, 3), (1, 4), (1, 6), (1, 12), (2, 3), (3, 4)]
    actual_five = search.ratios(5)
    assert actual_five == expected_five
    five_shared_factors = []
    for a, b in actual_five:
        gs = [g for g in range(1, 13) if (12 // (a*b)) % g == 0]
        expected_pairs = [(2*g*a, 2*g*b) for g in gs]
        five_shared_factors.append(dict(a=a, b=b, shared_g=gs, defect_pairs=expected_pairs))
    all_divisors = [d for d in range(1, 13) if 12 % d == 0]
    normalized_pairs = set()
    for u in all_divisors:
        for v in all_divisors:
            if u < v:
                g = gcd_exact(u, v)
                normalized_pairs.add((u//g, v//g, g))
    reconstructed = {(a, b, g) for a, b in actual_five
                     for g in range(1, 13) if (12 // (a*b)) % g == 0}
    assert normalized_pairs == reconstructed

    # Check coefficient generation independently against all divisor-pair ratios.
    coefficient_tests = 0
    defect_tests = 0
    for k in range(1, 13):
        base, _ = lcm_interval(0, k)
        factorial = product(range(1, k + 1))
        c = factorial // base
        Q = base // k
        divisors = [d for d in range(1, Q+1) if Q % d == 0]
        reduced = set()
        for u in divisors:
            for v in divisors:
                if u < v:
                    g = gcd_exact(u, v)
                    reduced.add((u//g, v//g))
        assert set(search.ratios(k)) == reduced
        coefficient_tests += 1
        for n in range(201):
            value, _ = lcm_interval(n, k)
            D = product(range(n+1, n+k+1)) // value
            assert D % c == 0 and product(range(1, k)) % D == 0
            defect_tests += 1

    # Direct, independent multiplication is compared with the root isolator.
    root_tests = 0
    for k in range(2, 13):
        for a, b in search.ratios(k):
            for digits in (1, 3, 8):
                lo, hi = search.exact_root_interval(a, b, k, digits)
                assert a * lo.numerator**k <= b * lo.denominator**k
                assert b * hi.denominator**k < a * hi.numerator**k
                root_tests += 1

    def direct_center(t, k):
        result = 1
        for offset in range(-(k-1), k, 2):
            result *= t + offset
        return result

    general_direction_tests = 0
    direct_scale_tests = 0
    general_roots = []
    limit = 60
    for k in range(2, 11):
        for a, b in search.ratios(k):
            for q in range(1, 8):
                for p in range(q+1, 3*q+1):
                    if gcd_exact(p, q) != 1:
                        continue
                    expected = []
                    for d in range(1, limit+1):
                        direct_scale_tests += 1
                        if d*q < k+1 or d*(p-q) < 2*k:
                            continue
                        if a*direct_center(d*p, k) == b*direct_center(d*q, k):
                            expected.append(d)
                    found = search.general_scales(a, b, p, q, k)
                    assert [d for d in found if d <= limit] == expected, (k,a,b,p,q,found,expected)
                    for d in found:
                        assert d > 0 and d*q >= k+1 and d*(p-q) >= 2*k
                        assert a*direct_center(d*p,k) == b*direct_center(d*q,k)
                        general_roots.append(dict(k=k, a=a, b=b, p=p, q=q, d=d))
                    general_direction_tests += 1

    quadratic_direction_tests = 0
    quadratic_controls = []
    for a, b in actual_five:
        for q in range(1, 13):
            for p in range(q+1, 3*q+1):
                if gcd_exact(p,q) != 1:
                    continue
                def fifth(t):
                    return product(range(t-2, t+3))
                expected = [d for d in range(1, limit+1)
                            if a*fifth(d*p) == b*fifth(d*q)]
                found = search.length_five_scales(a,b,p,q)
                assert [d for d in found if d <= limit] == expected, (a,b,p,q,found,expected)
                assert all(a*fifth(d*p) == b*fifth(d*q) for d in found)
                quadratic_direction_tests += 1
    for a,b,p,q in ((1,6,4,3),(1,2,8,7)):
        scales = search.length_five_scales(a,b,p,q)
        assert 1 in scales
        checked = validate_record(dict(n=q-3,m=p-3,k=5))
        assert not checked["valid_counterexample"] and checked["lcms_equal"]
        quadratic_controls.append(dict(a=a,b=b,p=p,q=q,scales=scales,original_statement=checked))
    assert search.general_scales(2,5,15,13,6) == []

    source_hash_after = hashlib.sha256(search_path.read_bytes()).hexdigest()
    assert source_hash_before == source_hash_after, "Search code changed during audit"
    return dict(
        problem="JSP-000550 / Erdos 677",
        checked_at=datetime.now(timezone.utc).isoformat(),
        validator_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        search_source=str(search_path.resolve()), search_sha256=source_hash_before,
        all_assertions_passed=True, complete_conjecture_proof=False,
        scope="Independent exact witness checker; bounded algorithm sanity tests only. No universal negative result.",
        rejected_controls=controls, five_coefficient_shared_factors=five_shared_factors,
        coefficient_length_tests=coefficient_tests, defect_interval_tests=defect_tests,
        root_interval_tests=root_tests, general_direction_tests=general_direction_tests,
        directly_enumerated_scales=direct_scale_tests,
        direct_scale_bound=limit, general_roots_in_tested_directions=general_roots,
        quadratic_direction_tests=quadratic_direction_tests,
        quadratic_overlap_controls=quadratic_controls,
        checked_search_reports=[check_report(path) for path in reports],
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    single = sub.add_parser("check")
    for name in ("n", "m", "k"):
        single.add_argument("--"+name, required=True, type=int)
    single.add_argument("--right-length", type=int)
    single.add_argument("--trace", action="store_true")
    report = sub.add_parser("report")
    report.add_argument("paths", nargs="+", type=Path)
    audit = sub.add_parser("audit")
    audit.add_argument("--search-source", required=True, type=Path)
    audit.add_argument("--reports", nargs="*", default=[], type=Path)
    audit.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()
    if args.command == "check":
        record = dict(n=args.n, m=args.m, k=args.k)
        if args.right_length is not None:
            record["right_length"] = args.right_length
        print(json.dumps(validate_record(record, trace=args.trace), indent=2))
    elif args.command == "report":
        print(json.dumps([check_report(path) for path in args.paths], indent=2))
    else:
        result = do_audit(args.search_source, args.reports)
        args.out.write_text(json.dumps(result, indent=2)+"\n")
        print(json.dumps({key: result[key] for key in (
            "all_assertions_passed", "complete_conjecture_proof", "search_sha256",
            "defect_interval_tests", "general_direction_tests", "directly_enumerated_scales",
            "quadratic_direction_tests")}, indent=2))


if __name__ == "__main__":
    main()
