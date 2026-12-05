"""Verify an exact one-step frozen-prefix optimum using adjacent positive and negative witnesses."""
import argparse
import json
from pathlib import Path

import search
from verify_binary_cut import verify as verify_exclusion


def verify(donor_path, witness_path, exclusion_path):
    old_horizon, donor = search.read(donor_path, dyadic=False)
    witness_horizon, witness = search.read(witness_path, dyadic=False)
    exclusion = json.loads(exclusion_path.read_text())
    target = old_horizon + 1
    if exclusion["horizon"] != target or witness_horizon < target:
        raise ValueError("incompatible one-step horizons")
    differences = set(donor) ^ {n for n in witness if n < target}
    if not differences:
        raise ValueError("candidate agrees with every donor bit")
    first = min(differences)
    if exclusion["fixed_below"] != first + 1:
        raise ValueError("the feasible and infeasible cutoffs are not adjacent")
    leaves = verify_exclusion(donor_path, exclusion_path)
    print(f"Exact maximal frozen cutoff at H{target} is {first}. "
          f"The positive witness agrees below {first}. "
          f"{leaves} exact dual leaves exclude cutoff {first + 1}.")
    return first


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("donor", type=Path)
    parser.add_argument("witness", type=Path)
    parser.add_argument("exclusion", type=Path)
    args = parser.parse_args()
    verify(args.donor, args.witness, args.exclusion)
