"""Reconcile the 43-case cell closure with the per-cell pencil density bounds."""
from fractions import Fraction
from pathlib import Path
from runpy import run_path
import json


def main():
    here = Path(__file__).resolve().parent
    read = lambda filename: json.loads((here/filename).read_text())
    verified = run_path(str(here/"stripe_720_deep19.py"))
    receipt = read("deep-19-complete.json")
    assert verified["closed"] == set(range(43)) and len(verified["used"]) >= receipt["new_primes"]
    tree = read("stripe-720-tree-density.json")
    pencils = read("stripe-720-conditional-pencils.json")
    assert [row["anchor"] for row in tree["cases"]] == pencils["old_cells"]
    missing = Fraction(0)
    excluded = 0
    for row, num in zip(tree["cases"],pencils["survival_ceiling_numerators"],strict=True):
        if row["anchor"] == receipt["closed_coarse_cell"]:
            assert row["source"] == receipt["base_source"]
            excluded += 1
            continue
        _, _, B, _, D = row["source"]
        assert B*D % 4320**2 == 0
        weight = Fraction(1,(B*D//4320**2)*4320*6)
        old = Fraction(*map(int,row["upper"]))
        pencil = Fraction(int(num),int(pencils["survival_ceiling_denominator"]))
        missing += weight*old*pencil
    assert excluded == 1
    assert str(missing) == receipt["conditioned_missing_upper"]
    assert str(1-missing) == receipt["conditioned_coverage_lower"]
    print("Covered stripe fraction is at least",1-missing)
    print("Remaining stripe fraction is at most",missing)


if __name__ == "__main__":
    main()
