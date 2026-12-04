"""Compare signed determinants against the original rational matching recurrence."""
import hashlib
import json
import sys
from fractions import Fraction
from math import comb, factorial, prod
from pathlib import Path

here = Path(__file__).resolve().parent
source = next(folder for folder in (here / "circle-family", here.parent / "wastlund-circle-family")
              if (folder / "independent_anchor_schur.py").is_file())
sys.path.insert(0, str(source))
from independent_anchor_schur import numerator


def determinant(k, m, n):
    matchings = comb(m, k) * comb(n, k) * factorial(k)
    leading = matchings * Fraction(k, m * n) ** k
    pivots = [Fraction(m * n * q, k * (m - i + q) * (n - k + i))
              for i in range(1, k + 1) for q in range(1, i + 1)]
    assert all(Fraction(1, k) <= v <= 1 for v in pivots)
    return leading * prod(pivots)


def main():
    rows = []
    for k in range(1, 13):
        for m, n in ((k, k), (k + 1, k), (k, 3*k+1), (k+2, k+3), (4*k+1, 6*k+5)):
            p = numerator(k, m, n)
            expected = determinant(k, m, n)
            actual = (-1) ** (len(p) - 1) * Fraction(p[-1], p[0])
            assert actual == expected > 0
            assert expected == determinant(k, n, m)
            record = str(actual)
            rows.append({"k":k, "m":m, "n":n, "degree":len(p)-1,
                         "determinant_sha256":hashlib.sha256(record.encode()).hexdigest()})
    result = {"test":"Original polynomial leading/constant coefficients and row/column symmetry",
              "exact_identities":2*len(rows), "rows":rows}
    (here/"SPECTRAL_DETERMINANT_CHECK.json").write_text(json.dumps(result, indent=2)+"\n")
    print(2*len(rows), "exact rational identities passed")


if __name__ == "__main__":
    main()
