# A353709: checked supporting results, full problem unresolved

## Completion boundary

The original target is `OMA.S_oeis_a353709.main : Function.Bijective a`.
This run did **not** prove or refute that statement. It created no new upstream PR and observed no new upstream merge. There is no verified cash prize for A353709.

`PrefixCover.lean` is a research module. It deliberately contains no `OMA.solution` or `OMA.disproof`. Do not put it into the exact root submission path or describe the research checker receipt as an official root acceptance.

## Kernel-checked results

All four declarations in `OMA.A353709PrefixCover` compiled successfully:

1. `three_mask_cover_before`: every natural `m < a (n+2)` is the bitwise union of three pairwise disjoint values whose indices are all strictly below `n+2`.
2. `prefix_three_mask_cover`: the inclusive variant, allowing `m <= a (n+2)` and indices at most `n+2`.
3. `cubic_bound_at_choice`: `a (n+2) <= (n+2)^3`.
4. `growth_cubic`: `a n <= n^3` for every natural `n`, including both seed terms.

The growth proof chooses a triple of earlier indices for each smaller value. Taking the bitwise union recovers the value, so the encoding is injective into a set of `(n+2)^3` triples. This is a complete proof of the stated supporting theorem, not evidence for unproved surjectivity.

The history and submask helpers are explicitly credited in the source to Air-crypto's proposed R2 reduction, upstream PR 168358, commit `0face6fe204e7e446f12ecb4f0aab3e62b4b6917`. We retain the occurrence-index bounds to obtain the new finite-prefix statement.

## Exact receipt

- Evidence commit: `f146281c663453472384d93fa2a40bde6fadcdd7`.
- Lean source SHA-256: `3d2d9a61355d4e5d547bc4d5565ec15668e93a1aacbb480082e528093ab67b95`.
- [Successful workflow run](https://github.com/tharunekam/math-work/actions/runs/47074511164), job `144142125225`.
- Artifact `15702862369`, ZIP SHA-256 `71afceedc151e3b46dcc1b5579418484112a9cd138b5998291e473bccc48f856`.
- Lean 4.33.1, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
- Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
- Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- Canonical statement/checker source `a863f1f4d19cd28d108a7c9d19934c556da2caff`.
- Both process exits were zero. The eight compiler messages were informational. Each declaration's axiom report was exactly `propext`, `Classical.choice`, `Quot.sound`, with no `sorryAx`.
- Full original logs, source bytes, provenance, and an independent root review are in `verification/attempt-4/`.
- Fleet control recorded `kernel_checked` with artifact kind `research`, and explicit `full_root_solved: false`, at control commit `cfa60999e4e83cf469c81d1f2e754b45b180ebc5`.

Attempts 1 and 2 failed before candidate compilation: an unavailable Docker init binary, then read-only dependency-cache metadata. Both failures are preserved. The fix builds only the pinned, hash-checked canonical dependency before staging the candidate; candidate compilation still runs offline with read-only dependencies and compiled imports. Attempt 3 checked the two cover declarations; attempt 4 added the growth proof. No upstream checker was changed.

An independent archival audit found that text-mode upload had normalized carriage returns in `cache.log` for attempts 2–4. The checked Lean source, compiler messages, axiom reports, exits, and provenance were unaffected. The archival repair restores the original log bytes and adds each original downloaded ZIP unchanged, including all members of the two failed runs. `verification/archival-audit.json` records the pre-repair discrepancy and the expected original Git blob and SHA-256 hashes; this is a byte-preservation correction, not another proof check.

## Mathematical work not yet checked in Lean

`two-bit-independent-review.md` and `general-mask-research.md` contain independently reviewed arguments that:

- every bit occurs in infinitely many terms;
- a permanently absent two-bit mask forces a rigid alternating projection, with return gaps three or four;
- the graph of absent two-bit masks has maximum degree two and has no path of three edges on four distinct vertices;
- its components are therefore isolated vertices, single edges, or paths on three vertices;
- among the first `h` bits, at most `floor(2*h/3)` of the two-bit masks are absent.

`quantitative-research.md` and the growth review retain the stronger handwritten bound `27*a(n) <= (n+2)^3` and logarithmic bounds on the largest popcount in a prefix. The checked source proves the weaker cubic constant only. Do not conflate these statuses.

The final note `record-partition-and-priority.md` adds an unchecked greedy-priority lemma: if a bit is absent from three consecutive supports, then `a(t+3) <= a(t) + bit`. Immediately before a first new power `H = 2^B`, this forces the three predecessor supports to partition every lower bit, so their values sum to `H-1`. The note proves the statement and records conditional cross-row inequalities; it does not close the missing-mask gap. No new Lean declaration was checked for these last observations.

## What remains

We have not excluded one isolated absent pair, one three-vertex absent-edge component, or a larger missing mask. Neither growth nor unbounded Hamming weight supplies the missing argument. A previously proposed R2 reduction turns surjectivity into arbitrarily late adjacent terms divisible by every power of two; that infinitude is still unproved.

Two explored shortcuts fail. Prefix heredity and local spacing alone admit nongreedy countermodels. Within a single five-element outside row of a hypothetical three-vertex component, numeric ordering can coexist with the projected grammar; a proof must use competition between different outside rows or another genuinely global property of the greedy minimum.

Continue from these exact gaps. Do not re-run the unchanged successful Lean file, repeat the 20,000-term experiment, claim the existing R2 as new, or submit a supporting lemma as a complete root solution.

## Ownership and continuation

This research was performed under worker `w10`, run `w10-20261203-71932e91-fresh-root`, worker generation 13, exact target `oeis-a353709`, target generation 1. The public desk initially reported no other workers. PLAN note 1065628, checked-cover note 1070037, and final supporting-research/handoff note 1076310 were posted under the live lease. Lease tokens are deliberately excluded from the repository.

Live `math-fleet-control/CONTROL.json` is authoritative for lease status. A later worker must acquire a fresh fence and refresh public ownership before resuming. The independent audits in the adjacent `additional-triage/` directory exclude already-solved, already-claimed, and weakened targets. In particular, MO162476 has a published all-order solution by Dukes and Niezen, and MO463222 has a prior checked 20-dimensional disproof. Neither was claimed or submitted here.

The older complete MO341854 submission is separate: upstream PR 177886, exact head `e1a6d5dcfebf0ca3236caa9649b06868de695b85`. The 09:44:35 UTC read on 3 December 2026 showed open/unmerged. At 09:49:12 UTC an independent Git-tree check confirmed that `proofs/mo-341854.lean` is absent from upstream main commit `68a5d9e4622c792489f37b7f3467c287cc68bbf0`. The submitted proof blob still matches its recorded SHA-256. See the adjacent `publication-status/PUBLICATION_STATUS.md` and immutable receipt. Preserve the existing PR rather than creating a duplicate. Record completion only after a fresh upstream merge and exact-proof readback.
