# The 21/40 gap from the pinned triangular explicit formula

Dian Chen's [4.33.1 replay](https://github.com/okcd00/primes-between-cubes/tree/642830bf082e5e6862e79a1b82ee1cd9e8d256e7/research/cryptids/backport433) provides four lemmas for arbitrary endpoints. It uses the credited Cryptids analytic estimates and Steve Hubbard's pointwise zero estimate. The original independently checked [v1 result](https://github.com/okcd00/primes-between-cubes/releases/tag/v1) has the Riemann hypothesis as a premise and specializes the lemmas to consecutive cubes. The present calculation specializes those same general inequalities to every sufficiently large lower endpoint. Its three local Lean modules await independent compiler receipts.

Write the lower endpoint as `m^80` for real `m ≥ 100000`, and use the interval of length `m^42`, centered at `x = m^80 + m^42/2`. With `h = m^42/2`, `b = m^80 + m^42` and `T = m^38`, the inequalities `b ≤ 2m^80`, `sqrt b ≤ 2m^40`, `log b ≤ 81m` and `log T ≤ 38m` control every error term. The explicit zero sum contributes at most `(31 + 4064)m^83`, the prime-power contribution is at most `162m^83` and the vertical contour loss is at most `4000m^80`. The horizontal remainder contributes `h²/60`. Their sum is less than `h²`, so a prime contributes positively to the triangle. The common contour height `U ≥ T` comes from `exists_triangle_remainder_bound`; `triangle_residue_bound` holds uniformly for all such U.

For an integer lower endpoint n take `m = n^(1/80)`. Raising the resulting length bound to the fortieth power gives `(p − n)^40 ≤ n^21`. The ordinary RH premise remains explicit in `TrianglePowerWindow.lean`. The separate `CanonicalTriangleGap.lean` consumes Alpöge's frozen external `riemannHypothesis` theorem; the sibling `provider-port/sources.json` records that revision, the canonical OMA source pins and the upstream import limit.

The two new proofs use public declarations from the external projects. This directory does not repackage their source or claim a proof of RH or of the full Erdős conjecture. The source and arithmetic record is in `source-audit.json`.

## Replaying the conditional theorem

Check out the Chen and Cryptids revisions in `source-audit.json`, set `CHEN` and `CRYPTIDS` to their directories and `HERE` to this directory. Use the stock 4.33.1 toolchain and fresh `WORK` and `OUT` directories.

```bash
python3 -I "$HERE/check_triangle.py" prepare "$CHEN" "$CRYPTIDS" "$WORK"
cd "$WORK"
mapfile -t roots < mathlib-roots.txt
lake exe mathlib/cache get "${roots[@]}"
python3 -I "$HERE/check_triangle.py" verify "$WORK" "$OUT"
```

The checker compiles the Mathlib numeric theorem first, builds the five original Cryptids inputs and compatibility files using Chen's pinned patches, then compiles the triangle modules and our two RH-conditional theorems. Each owned declaration must compile under `warningAsError` and print an axiom inventory contained in Lean's three standard axioms. The conditional replay needs no RH archive and no finite prime-witness computation.
