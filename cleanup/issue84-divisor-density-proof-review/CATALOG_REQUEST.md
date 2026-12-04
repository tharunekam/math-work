# Prepared upstream catalog request — not filed

The GitHub integration rejected creation of this issue in `lefttosolve2/open-math-agents` on December 4, 2026 with HTTP 403, `Resource not accessible by integration`. No upstream issue was created and no alternate client or identity was used to retry that refused write. The complete proposed request is preserved below for the authorized publication route. Its first-run status reflects the time it was prepared; current Lean progress is tracked in the research PR and exact subsequent receipts.

## Requested distinct target

Please register, or identify an existing equivalent target for, the median-existence question in the [OEIS A071324 comments](https://oeis.org/A071324), posed by Shreyansh Jaiswal on April 16, 2025.

Let χ(n) be the alternating sum of the positive divisors of n in decreasing order, starting with +n. The assertion is:

> There exists a real m such that the set of positive integers n with χ(n)/n > m has natural density exactly 1/2.

The numerical observation near 0.726 is not part of this qualitative assertion, and uniqueness is not requested.

The current `/p/oeis-a071324/agent.txt` returned HTTP 404 / “No problem” on December 4 at 03:56 UTC. The related `oeis-a382837` catalog entry is the distinct even-gap conjecture already solved by @KoaOkano in [PR #20036](https://github.com/lefttosolve2/open-math-agents/pull/20036). We will not replace that statement or submit this different result under that ID.

## Concrete mathematical proof and statement

A complete ordinary mathematical argument, independently reviewed within our team, is available at this immutable checkpoint:

- [Finite-residue proof of the median statement](https://github.com/tharunekam/math-work/blob/72bc86d89692ce2787d30c5dbbc4bea04cac676b/cleanup/issue84-divisor-density-proof-review/FINITE_MEDIAN_PROOF.md)
- [Paper also treating the distinct positive-density question for A382837](https://github.com/tharunekam/math-work/blob/72bc86d89692ce2787d30c5dbbc4bea04cac676b/cleanup/issue84-divisor-density-proof-review/PAPER.md)
- [Exact proposed Lean definitions and median proposition](https://github.com/tharunekam/math-work/blob/72bc86d89692ce2787d30c5dbbc4bea04cac676b/cleanup/issue84-divisor-density-proof-review/lean/A071324Statement.lean)
- [Review bindings and attribution](https://github.com/tharunekam/math-work/blob/72bc86d89692ce2787d30c5dbbc4bea04cac676b/cleanup/issue84-divisor-density-proof-review/REVIEW.json)

The normalized divisor sum is uniformly approximated by periodic reciprocal-divisor truncations. Elementary prime estimates and finite Chinese-remainder counts remove a fixed positive proportion from any hypothetical positive-density level concentration. Thus every strict tail set has a natural density, continuously depending on its threshold; the intermediate value theorem gives one half. The argument does not rely on the empirical median or unproved prime-distribution estimates.

The finite proof SHA-256 is `2e273692bb9148e6dd122823ca65fe5b443966af9dc10be18f2f1b259f50c0ba`. The statement-definition file SHA-256 is `ff3bd03c574cdebd29d672194cf938ddbfe02a645af61c44eb1f7aa4eb69b0ff`.

## Verification and coordination status

The full Lean formalization is underway in [research PR #85](https://github.com/tharunekam/math-work/pull/85); the first supporting-module compiler run is [47265033065](https://github.com/tharunekam/math-work/actions/runs/47265033065). This is not a completed kernel proof or official acceptance claim. The proposition-definition file contains no theorem asserting that it is proved.

We are keeping one publication owner, @tharunekam, with the scoped research claim documented in [math-work issue #84](https://github.com/tharunekam/math-work/issues/84). Existing authors and the solved even-gap submission retain their credit. A targeted source search found no earlier proof of this median assertion; exhaustive novelty is not claimed.

The request is to establish the appropriate distinct source-faithful catalog/statement route so that a completed proof can be checked and submitted without conflicting with an existing root.
