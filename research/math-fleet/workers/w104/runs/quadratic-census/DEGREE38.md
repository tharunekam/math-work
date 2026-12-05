# Exact computational classification in degree 38

The 37 standard Frobenius orbits exhaust the differentially 4-uniform power permutations in degree 38. The computation supplies a finite upper bound. W23's verified all-degree family theorem supplies the lower bound. There is no Lean verdict for this finite upper bound or the all-even classification.

With q=2^19 there are 183,250,539,864 unit exponents modulo q²−1, forming 4,822,382,628 Frobenius orbits. The subfield uses the polynomial X^19+X^5+X²+X+1. The full field is its quadratic extension by u²+u+1. Inputs in final.csv pack the constant component into the low 19 bits and the u coefficient into the high 19 bits.

| Stage | Exact result |
|---|---|
| Restriction to GF(2^19) | 39 of 27,594 base orbits have uniformity at most four, each with uniformity two. The other 27,555 base orbits have six-input certificates. |
| Lift through the coprime factors 524287 and 524289 | 39 × 174,762 = 6,815,718 normalized classes. |
| Combined base and trace-one input slices | 10,311,965,218 trace-one pair evaluations, with 6,814,937 certified rejections and 781 surviving classes. |
| Known families | 37 orbits from the inverse, Gold, Kasami and their compositional inverses. |
| Nonstandard survivors | 744, arranged into 372 reciprocal pairs. |
| Final full-field certificates | 369 norm-family pairs handled by fixing the imaginary output component, plus 3 other inverse pairs handled by a general collision search. Every final row records an actual output and three disjoint pairs. |

The coverage argument and the Dickson-polynomial identity are the same as in DEGREE34.md. NORM-SLICES.md derives the fixed-imaginary-output calculation. In each last-stage row, both orientations of all three pairs can be replayed using only polynomial multiplication, independent of the generation algorithms. A nonstandard degree-38 residue remains excluded after extension to every multiple of degree 38.

## Reproduction

```sh
mkdir -p replay38
for name in subfield_sieve two_slice replay norm_collision lowmem_collision
do
  c++ -O3 -std=c++17 -Wall -Wextra -Werror "$name.cpp" -o "replay38/$name"
done
replay38/subfield_sieve 19 0x27 > replay38/base.csv
python3 check_base.py 19 0x27 replay38/base.csv
replay38/two_slice 19 0x27 replay38/base.csv > replay38/slice.csv
replay38/replay 19 0x27 2 replay38/slice.csv
python3 nonstandard.py 19 replay38/slice.csv > replay38/residual.tsv
python3 degree38_finish.py replay38
python3 check_final.py 19 0x27 replay38/residual.tsv replay38/final.csv
sha256sum replay38/{base.csv,slice.csv,residual.tsv,final.csv}
```

| Output | SHA-256 |
|---|---|
| base.csv | ce3e333851bbc38c3feb61a9fa36585870d66dac61c276a453166b6500038400 |
| slice.csv | e4954a889a75cf3591f572c1cdc96b97b90d93fea4bbda963a64cbce9c524310 |
| residual.tsv | b4c67b112a37e967e225ff699254fac9a5090cbadf99067774337b00131ebb30 |
| final.csv | 6c52728fb02c76f968036f9ecff702d811f52468a4aee8516f6f46ba03a35c50 |
