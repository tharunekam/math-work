# Searching the remaining two-spike regime

Let r≥2, s>2r, x=10^r, y=10^s, and let L=2s+w, w≥2, be the length of a possible triangular input for the output T(2(x+y)). These inequalities include the scale regime left by the two-spike finiteness argument. The following search also covers smaller instances of it.

For every size satisfying these inequalities, a necessary condition is that the residues (r,s,w) modulo 180 belong to one of 55,632 classes out of 5,832,000. Thus 5,776,368 classes are rigorously excluded for arbitrary exponents. For 14,836 of the 32,400 pairs (r,s) modulo 180, every possible w is excluded. A direct bounded search found no exact input in 119,498,652 admissible word/length combinations, covering 45,162 distinct triangular target values at 2≤r≤40, 2r<s≤1200 and 2≤w≤64.

**Derivation.** From low to high the five nonzero digit jumps have sizes 1, 2, 1, 4, 2 at positions r, 2r, s, r+s, 2s. Start with input units digit u and choose each jump sign so that the resulting physical digit lies between 0 and 9. The final digit a must be positive. The squared integer 9(8m+1) for a triangular m satisfies

    9(8m+1) = 9−8u + 80(±x ±2x² ±y ±4xy ±2y²) + 8a·10^(2s+w).

Here the sign is the lower physical digit minus the next higher digit, divided by the step size. Modulo 25 the value is 9−8u; of the ten possible units digits only 0, 1, 5 and 6 give squares modulo 25. The signed walk then gives exactly 42 possible words at any fixed r,s,w. Repeated equal input digits at the upper end are fixed by the chosen length. The script reconstructs the actual input words and compares their decimal differences and quadratic-residue tests at three independent triples for each of the 42 branches.

For the general residue screen, use every odd prime p≤3000, p≠5, with 10^180≡1 modulo p. All three powers are periodic in the respective exponents modulo 180. For each r,s residue and each physical branch, intersect the sets of w residues for which the entire squared integer is a quadratic residue, including zero, at each prime. Only after intersecting over the primes do we take the union over branches. This enforces one consistent digit word throughout. The receipt also supplies a smaller period-60 control and the SHA-256 of each entire generated residue table.

For the finite exact search use the period-60 necessary screen and test each surviving integer for a perfect square with arbitrary-precision isqrt. This leaves 123,164 exact square tests. A positive result would be reconstructed as a full decimal word and checked against both triangular indices and D. There are no positive results in the indicated box. This does not exclude larger indices, larger w, or arbitrary triangular outputs.

Run from this directory with Python 3:
```sh
python periodic.py
python periodic.py --period 180 --prime-bound 3000 --out periodic-180.json
python exact.py
```
