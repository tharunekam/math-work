#!/usr/bin/env python3
"""Exact finite checks for uniform cells in SingerSmoothedLags.lean."""
from fractions import Fraction
from hashlib import sha1
from itertools import combinations
import json
from pathlib import Path


def replay():
    counts = dict(sidon_subsets=0, positive_lag_rows=0, source_atoms=0,
                  joint_density_endpoint_or_interior_checks=0)
    example = {}
    for modulus in range(2, 15):
        for k in range(2, modulus + 1):
            if modulus > k * k:
                continue
            scale = Fraction(k, modulus)
            height = Fraction(modulus, k * k)
            for marks in combinations(range(modulus), k):
                sums = [(x + y) % modulus for i, x in enumerate(marks) for y in marks[i:]]
                if len(sums) != len(set(sums)):
                    continue
                counts["sidon_subsets"] += 1
                atoms = []
                for j in range(1, min(9, k - 1) + 1):
                    row = [(marks[(i + j) % k] - marks[i]) % modulus for i in range(k)]
                    cells = [(scale * (d - Fraction(1, 2)), scale * (d + Fraction(1, 2)))
                             for d in row]
                    mass = sum(height * (b - a) for a, b in cells)
                    moment = sum(height * (b*b - a*a) / 2 for a, b in cells)
                    assert mass == 1 and moment == j
                    atoms.extend(row)
                    assert len(atoms) == len(set(atoms))
                    # At half-integers the left cell includes the shared endpoint.
                    # All density jumps occur there; integer centers probe every interior.
                    for u in range(2*modulus + 1):
                        level = sum(2*d - 1 < u <= 2*d + 1 for d in atoms) * height
                        assert 0 <= level <= 1
                        counts["joint_density_endpoint_or_interior_checks"] += 1
                    counts["positive_lag_rows"] += 1
                    counts["source_atoms"] += len(row)
                    if modulus == 13 and marks == (0, 1, 3, 9):
                        example[str(j)] = dict(mass=str(mass), first_moment=str(moment),
                                               spacing=str(scale), height=str(height))
    name = "SingerSmoothedLags.lean"
    source = Path(__file__).with_name(name).read_bytes()
    blob = sha1(f"blob {len(source)}\0".encode() + source).hexdigest()
    return dict(module=name, module_git_blob=blob, modulus_range=[2, 14],
                coverage=counts, zmod13=example, result="PASS")


if __name__ == "__main__":
    print(json.dumps(replay(), indent=2))
