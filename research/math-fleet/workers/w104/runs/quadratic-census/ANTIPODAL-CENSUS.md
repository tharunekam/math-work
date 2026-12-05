# Finite comparison of the antipodal classification

The full normalized derivative was evaluated on every GF(2^(2m)) input in each of the 78 parameter choices 1≤m≤12, 0≤k<m. Each result records the true maximum, the first output attaining it, and up to three disjoint input pairs. The field generator uses the first monic primitive binary polynomial in increasing integer order. The independent comparison recalculates the witness derivatives by carryless polynomial multiplication and checks membership in the applicable inverse, Gold, Kasami and Bracken–Leander Frobenius orbits.

| Half-degree m | Indices giving a 4-uniform permutation |
|---|---|
| 1 | 0 |
| 2 | 1 |
| 3 | 0, 1 |
| 4 | None |
| 5 | 0 |
| 6 | 3 |
| 7 | 0 |
| 8 | None |
| 9 | 0 |
| 10 | 5 |
| 11 | 0 |
| 12 | None |

For m≥4 this is exactly the ordinary theorem in ANTIPODAL-CUBICS.md, including the disappearance of noninvertible degree-four-uniform powers. For m=3 the extra k=1 is the reciprocal of the k=0 Gold exponent modulo 63. In the smallest half-degree the power is a Frobenius on the four-element field.

```sh
c++ -std=c++17 -O3 -Wall -Wextra -Werror antipodal_census.cpp -o /tmp/a401119-antipodal
/tmp/a401119-antipodal > antipodal-census.csv
python3 antipodal_compare.py
sha256sum antipodal-census.csv
```

Expected SHA-256 is ffbcda4083ce847b661858eb36c7a5ebbf46f3c206155f4b1f825367c5c19b2e. The independent replay should report all 78 diagnostics and standard-orbit comparisons passed.
