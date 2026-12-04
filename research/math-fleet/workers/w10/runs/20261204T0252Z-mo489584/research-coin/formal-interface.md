# MO489584 formal interface and w05 frontier

The registered declaration uses positive coin values, a doubling upper bound on the next coin, unbounded gaps and uniqueness of shortest unordered representations. W05’s checked conditional classification already proves the conclusion whenever shortest lengths are unbounded. The later w05 files supply stronger local constraints on a hypothetical bounded-length example. The global bounded-length case is still open. [Canonical statement](prior/statements/mo-489584.lean) · [Historical conditional proof](prior/ConditionalClassification.lean) · [Later status](prior/CURRENT_STATUS.json)

## Exact root and seam for the missing proof

Write `R : ℕ → Multiset ℕ` and `f n = (R n).card`. In `OMA.S_mo_489584`, `IsRep S n M` means every member lies in `S` and `M.sum = n`. `UniqueSSR S` supplies one minimum-cardinality multiset at each positive n and says that any other representation with that cardinality is equal to it. The two definition bodies in the standalone file match the canonical declaration exactly. The growth assumption is `∀ a ∈ S, ∃ b ∈ S, a < b ∧ b ≤ 2*a`. The gap assumption is `∀ D, ∃ a ∈ S, ∀ c ∈ S, a < c → a+D < c`. In particular, there is no assumed upper bound on the coin immediately before a long gap.

`OMA.CoinMaximum489584.binary_or_bounded_shortest_lengths` takes positivity, doubling, `UniqueSSR S`, a choice `R`, and `∀ n, IsShortest S n (R n)`. It returns binary equality or `∃ K, ∀ n, f n ≤ K`. The neighboring theorem `binary_of_unbounded_shortest_lengths` takes `∀ K, ∃ n, K < f n` directly. Their source lines are 633 and 568. The choice at zero is harmless. The empty multiset represents zero, and no cardinality can be smaller than zero. At positive n the first two components of the canonical witness already give `IsShortest`. W05’s `shortest_unique` also covers zero. [Verified source and original axiom log summary](prior/conditional-classification.receipt.json)

A sufficient new lemma must produce a **single spacing bound** from the bounded-length branch, in this quantifier order:

```lean
(∃ K : ℕ, ∀ n : ℕ, (R n).card ≤ K) →
∃ D : ℕ, ∀ a ∈ S, ∃ b ∈ S, a < b ∧ b ≤ a + D
```

Use the canonical gap hypothesis at precisely that D and the derived successor at precisely its witness a. Alternatively, a proof can derive arbitrarily high ranks directly from canonical gap witnesses. The existing `global_length_bound_of_binary_extra` gives `∀ n, f n ≤ k` if all powers through (2^k) are coins and there is an extra coin strictly between (2^k) and (2^{k+1}). That useful cap grows with the departure index (k).

## Checked local controls

| Existing declaration | Hypotheses and conclusion that matter in a root proof |
|---|---|
| [`tail_le_predecessor_of_binary_extra`](prior/resume-formal/PredecessorCeiling.lean) | With positivity, unbounded coins, unique SSRs, all powers through (2^k), and an interior extra coin, every coin (y>2^k) satisfies (f(n)≤f(y-1)) for all (n≥y). Doubling plus the existence of 1 supplies unbounded coins. The companion `predecessor_antitone_on_high_coins` assumes the cap (f(y-1)≤k). |
| [`rank_step_ray`](prior/resume-rankstep/RankStep.lean) | Requires positive Q, (q=f(x)≥1), every (2^i Q) for (i≤q) to be a coin, (x≥2^qQ), omission of Q from the actual optimal multiset at x, and (f(x+Q)≤q). Then (f(x+Q+tQ)≤q) for every t. |
| [`failed_mask_ray`](prior/resume-maskray/MaskRay.lean) | Given a center coin (a≥2^k), powers through (2^k) and a set of bit indices below k whose natural representation is strictly shortened, finds a nonempty submask J with minimum bit v, (|J|+v≤k), and a whole (2^v)-step ray bounded by (|J|). Its residue class and rank come from the extracted submask. |
| [`rank_step_ray_of_large_count_change`](prior/resume-marker/MarkerRay.lean) | Under the same rank-step size, chain and non-increase conditions, a changed multiplicity for some coin strictly greater than (2^qQ) replaces omission of Q. It gives the same forward ray. |
| [`encode_below` and `encode_block`](prior/audit/signed-block/SignedBlocks.lean) | Checked signed binary encoding and concatenation at block length 11. They control difference encodings. A signed equality by itself neither makes a multiset minimal nor fixes the rank on every residue. |

The later status records a paper-only height-five exclusion of normalized odd offset 19,093, extending the earlier reported exclusions of smaller offsets. Neither the normalization nor bounded computational ranges eliminate all departure indices. In particular, none of the checked ray lemmas supplies every residue class with a strict rank drop. Combining finitely many upper bounds at a common modulus still needs a coverage argument and, for descending rank, a strict drop on the relevant maximal class. Bounds by the current maximum can propagate forever without lowering it. The old period-one, rank-at-least-three issue is compatible with all of these conclusions. No weaker interpretation of `UniqueSSR` or missing assumption at zero resolves it.

## Provenance

The canonical statement was recovered from upstream tree `c04f6402e34c2fb146693290aafd20c052075f3a`, Git blob `a8ebae40168d79b9e4967653916a8150b6326c22`. W05’s conditional source and receipt were recovered at math-work `9b1a0b9f1ce803301e90e288fe5b076ea051484f`. The later status, all five of its referenced Lean sources, and their five named receipts were recovered at `0c85459471dfc82f508c9618e60c389e7eba0c18`. Every materialized file was checked against its Git blob and the five source SHA-256 values against the later status. These are historical compiler receipts, with no new root check. [Byte-level manifest](prior/manifest.json) · [W05 source and conditional receipt archive](https://github.com/tharunekam/math-work/tree/9b1a0b9f1ce803301e90e288fe5b076ea051484f/research/math-fleet/workers/w05/runs/20261203-254f0766-mo489584/formal) · [W05 follow-up archive](https://github.com/tharunekam/math-work/tree/0c85459471dfc82f508c9618e60c389e7eba0c18/research/math-fleet/workers/w05/runs/20261203-254f0766-brave-finish)
