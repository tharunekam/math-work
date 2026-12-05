"""Bound the exact one-step frozen prefix by checking both witnesses and first-change exclusions."""
import argparse
import hashlib
import json
from pathlib import Path

import search
from verify_binary_cut import verify as verify_upper
from verify_fractional_boundary import bounds


def check_case(node, fixed, rows):
    if "split" in node:
        if set(node) != {"split", "zero", "one"}:
            raise ValueError("malformed internal node")
        index = node["split"]
        if type(index) is not int or index not in rows or index in fixed:
            raise ValueError("split index is invalid or already fixed")
        return sum(check_case(node[key], fixed | {index: bit}, rows)
                   for key, bit in [("zero", 0), ("one", 1)])

    if set(node) != {"lower", "upper", "required", "box_max"}:
        raise ValueError("malformed dual leaf")
    coefficients = {}
    rhs = 0
    for side, sign in [("lower", 1), ("upper", -1)]:
        seen = set()
        for n, weight in node[side]:
            if type(n) is not int or n not in rows or n in seen:
                raise ValueError("invalid or repeated weighted row")
            if type(weight) is not int or weight <= 0:
                raise ValueError("invalid dual weight")
            seen.add(n)
            lo, hi, columns = rows[n]
            rhs += sign * weight * (lo if sign == 1 else hi)
            for j in columns:
                coefficients[j] = coefficients.get(j, 0) + sign * weight
    maximum = sum(c * fixed[j] if j in fixed else max(0, c)
                  for j, c in coefficients.items())
    if rhs <= maximum or rhs != node["required"] or maximum != node["box_max"]:
        raise ValueError("weighted rows do not exclude this subcube")
    return 1


def verify(donor_path, witness_path, upper_path, cases_path):
    cases = json.loads(cases_path.read_text())
    donor_hash = hashlib.sha256(donor_path.read_bytes()).hexdigest()
    if donor_hash != cases["source_sha256"]:
        raise ValueError("donor digest differs")
    old_horizon, donor_points = search.read(donor_path, dyadic=False)
    new_horizon, witness_points = search.read(witness_path, dyadic=False)
    if (type(cases["horizon"]) is not int or cases["horizon"] != old_horizon + 1
            or new_horizon < cases["horizon"]):
        raise ValueError("incompatible one-step horizons")
    upper = json.loads(upper_path.read_text())
    verify_upper(donor_path, upper_path)
    start, end = cases["first_index"], cases["last_index"]
    if (type(start) is not int or type(end) is not int or start > end + 1
            or end + 1 != upper["fixed_below"]):
        raise ValueError("case interval does not meet the verified upper bound")

    donor = set(donor_points)
    witness = {j for j in witness_points if j < cases["horizon"]}
    differences = donor ^ witness
    if not differences or min(differences) != start - 1:
        raise ValueError("first disagreement with the positive witness does not meet the interval")
    choices = [start - 1]
    leaves = 0
    proofs = cases["case_proofs"]
    if not set(proofs) <= {str(j) for j in range(start, end + 1)}:
        raise ValueError("proof index outside the interval")
    for j in range(start, end + 1):
        if str(j) not in proofs:
            choices.append(j)
            continue
        rows = bounds(donor_points, j, cases["horizon"])
        leaves += check_case(proofs[str(j)], {j: int(j not in donor)}, rows)
    if cases["survivors"] != choices[1:]:
        raise ValueError("claimed surviving positions differ from the proof")
    print(f"Verified feasible prefix {choices[0]}, {len(proofs)} first-change exclusions "
          f"and {leaves} conditional dual leaves. Possible maximal cutoffs: {choices}.")
    return choices


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ["donor", "witness", "upper", "cases"]:
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    verify(args.donor, args.witness, args.upper, args.cases)
