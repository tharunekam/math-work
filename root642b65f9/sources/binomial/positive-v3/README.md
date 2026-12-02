# OEIS A399743, verified witness for row 147

**Row 147 satisfies the conjectured 51-term bound.** The 26 positive and 25 negative positions below are disjoint, and their signed binomial sum is exactly F(147). Lean checked the theorem on the original positions, including the literal bound `(147 + 2) / 3 + 2`. The conjecture for every natural number remains open. The exact minimum for this row is also open.

| Sign | Positions in row 147 |
| --- | --- |
| Positive | 1, 5, 6, 7, 8, 15, 18, 21, 24, 25, 32, 33, 37, 43, 49, 60, 66, 69, 71, 78, 104, 110, 139, 140, 142, 146 |
| Negative | 0, 10, 17, 22, 23, 26, 34, 36, 39, 46, 47, 52, 56, 61, 62, 63, 64, 65, 67, 68, 80, 100, 101, 108, 130 |

The sums are 35059170956441993663441298144359441727731179 and 35059170956439640250623056891686489130239081. Their difference is **2353412818241252672952597492098**.

## Verification

Run `python verify_witness.py` from this directory. It uses standard Python to construct the row by Pascal's recurrence, cross-check it against the built-in binomial coefficient, compute Fibonacci by fast doubling, and verify the signs, cardinalities, folded vector and equality. `row147-witness51.json` contains all input data.

`Row147_explicit51.lean` contains the folded exact-cardinality theorem, the explicit signed-position theorem and the conjectured inequality at 147. `Row147_explicit51.log` records the axiom audit for all three. Each uses only `propext`, `Classical.choice`, and `Quot.sound`. With the campaign's pinned Mathlib environment active, run `lake env lean /absolute/path/to/Row147_explicit51.lean`. Fast binomial evaluation follows the proof in canonical reduction PR 36770. [OEIS A399743](https://oeis.org/A399743) · [Canonical reduction 36770](https://github.com/lefttosolve2/open-math-agents/pull/36770)

## How the witness was found

Folding symmetric positions gives 74 coefficients between −2 and 2. Exact joins modulo 690899083 and 33274 leave 105,560 possible partial assignments on 25 positions. The remaining 49 positions share a 48-dimensional integer kernel. The positive search ranked the partial assignments by the number of still-affordable coefficient vectors and a Gaussian estimate for their residual signed sum. This estimate determined search order. The final equality and the Lean proof use exact integers.

After recovering the earlier 52-term witness in a positive control, the search found the 51-term witness in ranked class 23. It had first-stage code 11601163587, second-stage code 4885712 and assigned cost 17. The candidate vector was unfolded into the two explicit sets above. `pos-top120.jsonl` records the 23 tested classes up to the successful result, and `pos-control.jsonl` records the positive control. The following commands reproduce the modular table and the positive search. The positive-only probe uses fpylll 0.6.4 and its standard runtime dependencies.

```sh
python modular_core.py --replay modular-core358.json
python targeted_positive.py --data . --control --out control-replay.jsonl
python targeted_positive.py --data . --first 0 --count 120 --out discovery-replay.jsonl
```

An earlier unrestricted integer search excluded every folded representation costing at most 35. Its receipt is `global-b35.json`. Together, these results put the minimum in the interval **36 through 51**. Python and GMP provide the lower-bound check, and Lean provides the upper-bound check. The following commands replay the lower bound. The search for a 51-term counterexample at row 147 ended once the witness was verified.

```sh
g++ -O3 -std=c++17 shifted_spheres.cpp -lgmpxx -lgmp -o /tmp/row147-shifted
python branch25_bound.py --data . --native /tmp/row147-shifted --budget 35 --replay global-b35.json
sha256sum -c MANIFEST.sha256
```
