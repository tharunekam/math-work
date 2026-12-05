# Exact computational classification in degree 40

The inverse orbit exhausts the differentially 4-uniform power permutations on GF(2^40). The complete search starts from 473,702,400,000 invertible exponents, or 11,842,560,000 Frobenius orbits. Of 24,000 subfield orbits on GF(2^20), exactly three have uniformity at most four. Their representatives are 1057, 177581 and 524287, each with uniformity four.

The restriction leaves 1,480,320 candidate orbits. A combined base and trace-one slice census visited 1,046,685,211 trace-one pairs. A second implementation independently replayed six equal full-field derivatives for each of the 1,480,315 rejected orbits. The five remaining normalized classes have base exponent 524287 and torus slopes 8, 128, 2048, 32768 and 524288. The last is the inverse. The first and fourth form an inverse pair, as do the second and third. A norm-family search found direct six-point certificates for these two pairs. Independent binary polynomial arithmetic verified both outputs, their six distinct inputs, reciprocity and coverage of all four orbits.

The polynomial basis for the subfield uses X^20+X^3+1. Write the extension as u²+u+η, with η the first subfield element of absolute trace one in binary polynomial order. In a packed integer the high twenty bits are the coefficient of u and the low twenty bits are the constant. Each entry x0, x1 or x2 in the CSV denotes its two inputs x and x XOR 1.

## Reproduction

Run from the directory containing the sources. The proof of normalization and of two-slice coverage is in DEGREE34.md. The fixed-output search is derived in NORM-SLICES.md.

```sh
mkdir -p replay40
for name in subfield_sieve two_slice replay norm_collision
do
  c++ -O3 -std=c++17 -Wall -Wextra -Werror "$name.cpp" -o "replay40/$name"
done
replay40/subfield_sieve 20 0x9 > replay40/base.csv
python3 check_base.py 20 0x9 replay40/base.csv
replay40/two_slice 20 0x9 replay40/base.csv > replay40/slice.csv
replay40/replay 20 0x9 3 replay40/slice.csv
python3 nonstandard.py 20 replay40/slice.csv > replay40/residual.tsv
replay40/norm_collision 20 0x9 replay40/residual.tsv > replay40/final.csv
python3 check_final.py 20 0x9 replay40/residual.tsv replay40/final.csv
sha256sum replay40/{base.csv,slice.csv,residual.tsv,final.csv}
```

The four expected SHA-256 digests are recorded in FINITE-REPLAY.json. This is an ordinary exhaustive computation. Validation of the finite upper bound by the official Lean checker remains open.
