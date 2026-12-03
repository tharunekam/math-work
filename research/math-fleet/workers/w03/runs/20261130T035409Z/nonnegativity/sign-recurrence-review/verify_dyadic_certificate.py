#!/usr/bin/env python3
"""Exact algebra checks for a conditional transfer criterion, not cyclotomic evidence."""
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def add(*forms):
    result = {}
    for form in forms:
        for name, coefficient in form.items():
            result[name] = result.get(name, Q(0)) + coefficient
    return {name: value for name, value in result.items() if value}


def scale(value, form):
    return {name: value * coefficient for name, coefficient in form.items()
            if value * coefficient}


def chain(values):
    result = [values[0] / 3]
    for previous, current in zip(values, values[1:]):
        result.append(current - previous / 3 + result[-1] / 2)
    return result


def rational(value):
    return {"numerator": value.numerator, "denominator": value.denominator}


def identity(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def main():
    # a = previous A, b = current A, f = previous F are independent symbols.
    a, b, f = {"a": Q(1)}, {"b": Q(1)}, {"f": Q(1)}
    next_f = add(b, scale(-Q(1, 3), a), scale(Q(1, 2), f))
    left = add(next_f, scale(-Q(1, 3), b))
    previous_h = add(f, scale(-Q(1, 3), a))
    defect = add(b, scale(-Q(1, 4), a))
    right = add(scale(Q(1, 2), previous_h), scale(Q(2, 3), defect))
    assert left == right == {"a": -Q(1, 3), "b": Q(2, 3), "f": Q(1, 2)}

    # The threshold ray is invariant: previous F=A/3 and next A=A/4.
    threshold_next_f = add(scale(Q(1, 4), a), scale(-Q(1, 3), a),
                           scale(Q(1, 6), a))
    assert threshold_next_f == scale(Q(1, 12), a)

    # An explicit abstract nonnegative A sequence with insufficient growth.
    fifth_values = [Q(1), Q(1, 5), Q(1, 25)]
    fifth_f = chain(fifth_values)
    assert fifth_f == [Q(1, 3), Q(1, 30), -Q(1, 100)]
    assert all(value >= 0 for value in fifth_values)
    assert all(current == previous / 5 for previous, current
               in zip(fifth_values, fifth_values[1:]))

    # Verify the finite defect certificate on that one targeted chain.
    defects = [fifth_values[j] - fifth_values[j - 1] / 4 for j in (1, 2)]
    certificates = []
    for j, actual in enumerate(fifth_f):
        weighted = sum((Q(2 ** k) * defects[k - 1] for k in range(1, j + 1)), Q(0))
        cleared = Q(2 ** j) * fifth_values[j] + 2 * weighted
        assert cleared == Q(3 * 2 ** j) * actual
        certificates.append({"j": j, "weighted_defect_sum": rational(weighted),
                             "cleared_sign_certificate": rational(cleared)})

    inputs = [
        ("TWO_ADIC_TRANSFER.md", "da9f1869feee60abe3aa4a22857693c4e90f299932d7cbc3c6e63552f06ab624",
         "a9867301ec8eafb699661d9b81582566fd1931ef",
         "research/math-fleet/workers/w10/runs/20261130T040152Z/cross-order-research/TWO_ADIC_TRANSFER.md"),
        ("TRANSFER_REVIEW.md", "ee6199bf9dbca1a8eee9c77bc5a3ac61dfc9f3b83e2e53e30f3681566d824111",
         "30382409cff0cb47fbad680c52f09bc9a8647bbd",
         "research/math-fleet/workers/w10/runs/20261130T040152Z/cross-order-research/independent_review/TRANSFER_REVIEW.md"),
    ]
    provenance = []
    for name, sha, blob, path in inputs:
        data = (HERE / "inputs" / name).read_bytes()
        info = identity(data)
        assert info["sha256"] == sha and info["git_blob"] == blob
        provenance.append({"local_path": "inputs/" + name, "repository": "tharunekam/open-math-agents",
                           "commit": "9ce33c73cbe0b4175331ca7e02b642dc1fcd199f", "path": path, **info})
    result = {
        "repository": "tharunekam/open-math-agents",
        "scope": "exact rational algebra for a conditional dyadic comparison criterion",
        "status": "exact_algebra_checks_passed",
        "local_identity_symbolic": True,
        "local_identity_coefficients": {name: rational(value) for name, value in sorted(left.items())},
        "quarter_threshold_ray_symbolic": True,
        "abstract_one_fifth_counterexample": [
            {"j": j, "A": rational(av), "F": rational(fv)}
            for j, (av, fv) in enumerate(zip(fifth_values, fifth_f))],
        "targeted_defect_certificates": certificates,
        "universal_sharpness_proof": "The note proves sharpness for every real 0 <= c < 1/4 using its exact geometric closed form and limit; this script checks only the symbolic local identity and explicit rational example.",
        "source_inputs": provenance,
        "note_sha256": identity((HERE / "SHARP_DYADIC_CRITERION.md").read_bytes())["sha256"],
        "script_sha256": identity(Path(__file__).read_bytes())["sha256"],
        "actual_cyclotomic_values_computed": False,
        "actual_quarter_dilation_inequality_proved": False,
        "actual_odd_base_nonnegativity_proved": False,
        "full_nonnegativity_proved": False,
        "kernel_checked": False,
        "remote_mutations": False,
    }
    (HERE / "EXACT_ALGEBRA_RESULT.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": result["status"], "abstract_counterexample_F_at_j2": "-1/100",
                      "actual_cyclotomic_values_computed": False}, indent=2))


if __name__ == "__main__":
    main()
