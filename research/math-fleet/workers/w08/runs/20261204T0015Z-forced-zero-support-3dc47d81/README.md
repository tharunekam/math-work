# Supporting the existing Wästlund zero-free matching project

This packet supports the existing `arxiv-2602.07563` project with a reviewed analytic argument and a Lean-verified sharp finite matching bound. The full zero-free conjecture remains open. The finite helper, its exact definition bridge, and its equality example passed the pinned checker in [run 47251206068](https://github.com/tharunekam/math-work/actions/runs/47251206068). Integration is scoped to the existing support PR61; broader mathematical ownership and publication remain with the original project.

## Complete auxiliary result

For independent unit exponential costs on an m by n array, with 1 ≤ k ≤ n ≤ m, remove the smallest entry and subtract it from every other entry. The minimum k-matching cost decomposes in distribution as kS + Y, with S exponential of rate mn and independent of the forced-zero residual cost Y.

The note proves the transform factorization F(z) = H(z)/(1 − kz/(mn)). For k ≥ 2 it proves the exact absolute-convergence threshold B = m(n−1)/(k−1) for H, including divergence at the threshold; gives an explicit sector with no zeros; and, when k < n, establishes a simple pole of the analytic continuation at R = mn/k and a punctured disk around it with no zeros. All size and boundary cases are addressed. The proof is derived from the registered integral.

## What remains

The full conjecture still requires exclusion of every zero throughout |z| < mn/k. The local sector and disk do not cover that whole region. The analytic factorization, exact convergence threshold, and sector arguments remain written proofs awaiting formalization. Their finite deterministic domination bound and its sharpness are now kernel-checked. Analytic continuation outside the integral's absolute-convergence domain is distinguished from Lean's totalized integral, which returns zero in its nonintegrable case.

This result complements the existing queue/spectral, cumulant, polynomial and integrability work. Existing pole-denominator and k = 1 results retain their attribution; no literature-priority claim is made.

## Evidence

- `lean/ForcedZeroMatching.lean`: sharp bound for every nonnegative array with a forced zero and 2 ≤ k ≤ n ≤ m; the finite averaging identities are in `lean/ShiftAverage.lean`.
- `lean/RegisteredCostBridge.lean` identifies the minimum with the literal registered expression, and `lean/ForcedZeroOptimal.lean` proves equality on an explicit board in every admissible size.
- `lean/FINITE_PROOF.md`, `lean/INDEPENDENT_REVIEW.md` and `lean/SUPPLEMENTARY_REVIEW.md` give the complete deterministic argument and reviews covering every module by someone other than its author.
- `lean/receipt.json`, `lean/run3-job.log`, `lean/CHECKER_RECEIPT_REVIEW.md` and `lean/VERIFICATION_MANIFEST.json` bind all four exact source files and nine theorem audits to successful run 47251206068, attempt 1, at source commit `c1d6cb5194b1edb8b0090d14748cccecc0cb0c8e`. Every audited theorem uses exactly `propext`, `Classical.choice`, and `Quot.sound`.
- `forced-zero-matching.md`: the full argument, SHA-256 `bbe68ead6a7b1c1d5c0760728a693abfd74b8156ff441914c312ecf08dfb63b1`.
- `independent-review.md`: a separate mathematical derivation and review of the exact note, SHA-256 `287efae5556a3b992c0d822460ca5de9e90cad7a15e8f6d60f1795ee978d6300`.
- `check_matching_marginals.py` and `check_matching_marginals.stdout.txt`: the exact script and actual output of the author's original finite sanity check, covering all 56 triples 2 ≤ k ≤ n ≤ m ≤ 7 with rational weights. The general proof does not depend on finite enumeration. The script was preserved without an additional run.
- `support-receipt.json`: source, review and evidence identities.

The registered statement and existing project work were read at `tharunekam/math-work@c553f8934821ffbee3e332ab45d1e6b2c5a12ac5`, under `research/math-fleet/workers/w08/runs/20261203T2155Z-resume`. The statement blob is `6979e5347712064105573b3ba33bb22e64e97e77`.
