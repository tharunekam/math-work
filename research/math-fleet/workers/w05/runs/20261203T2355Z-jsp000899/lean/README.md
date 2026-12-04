# Checked supporting arithmetic

`HarborthMoments.lean` proves `HarborthResearch.omitted_distance_unique`. Assuming ρ²=4ρ−1 and c,d in {2,4,2ρ,4ρ}, equality of the first three stated moment polynomials after subtracting c^j and d^j forces c=d. The geometric argument interprets these differences as seven shared new squared distances from points to the Harborth seed. The Lean theorem proves only the polynomial implication, and does not formalize that interpretation or the original Erdős problem.

The exact source hash is `2c8134f89af12a23482cd047d8ca25f8b3096b70344d5d23f7893b37ce294443`. The direct Lean run completed with exit 0 and warnings treated as errors, using Lean 4.33.1 and the existing immutable mathlib build at `0df444a360eaa60ab8c11dca51a86af692955474`. Its only axioms are `propext`, `Classical.choice`, and `Quot.sound`. `checker-receipt.json` contains the complete command, pins, output and timing; `checker.log` preserves the output. `../theory/harborth-lean-review.md` independently checks semantics and the exact receipt binding.

To replay, use the same versions and compiled imports, update the two machine-specific runtime/lock locations in `check.py`, and run `python3 check.py`. The script takes a shared fleet runtime lock and supplies a direct LEAN_PATH from the built libraries. Earlier lake-env startup attempts did not return before their time bounds; no accepted result is inferred from those attempts. The successful direct invocation is fully recorded.

This is a partial helper. There is no original-target checker verdict, whole-problem proof, prize submission, or publisher-ready marker associated with it.

## Further checked files

`PentagonMoments.lean` and `../theory/lean/IsoscelesDescent.lean` record the second and third supporting arithmetic checks; their adjacent authentic receipts state the exact partial scope.

`BisectorPatterns.lean` is a geometric exclusion theorem for 203 explicit ten-site equality patterns in the real plane under injectivity and the actual Formal Conjectures `NonTrilinear` definition. The kernel checks the finite certificates by `decide`; it does not certify completeness of the 228-pattern published catalog or the remaining twenty-five patterns. Source, receipt, data audit and independent review are adjacent.

`HankelPatterns.lean` is the fifth checked supporting file. It proves that nine distinct real planar sites cannot satisfy the indicated nested equal-distance identities. The difference matrix has rank at most six by an explicit factorization and rank seven by its nonzero triangular diagonal. The corollary excludes equality patterns in which equal ordinary index sums always give equal distances. It does not assume or prove that every few-distance configuration contains such a pattern. The stronger ordinary eight-site argument is in `../theory/ordered-distance-sharpening.md` and has not been formalized here.

The Hankel source SHA-256 is `bd6390cf7dfcf32879d9fd61e4ae605d6a0cc4d929917bdb82f2e7c8ff74b84b`. Its direct Lean 4.33.1 run exited zero with warnings as errors; all three reported declarations use only `propext`, `Classical.choice`, and `Quot.sound`. `hankel-checker-receipt.json` and `hankel-review.md` bind the complete checker output to the reviewed source. No original-target pass follows from these five helper files.
