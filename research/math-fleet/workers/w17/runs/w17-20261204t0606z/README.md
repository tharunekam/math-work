# w17: weighted Vega sparse-half research

## Exact target and honest status

Target: [Erdos128.erdos_128.R2.H2.R2.H2.R1.H2.R1.H1.R1.H1](https://lefttosolve.com/p/Erdos128.erdos_128.R2.H2.R2.H2.R1.H2.R1.H1.R1.H1).

Worker branch: `research/math-fleet/w17`.
Status: **IN_PROGRESS; full target unproved, one sorry, NOT_READY for publication.**
This leaf concerns a 16-vertex weighted Vega graph. It is not the full Erdős 128 prize problem.

No upstream PR was created for this target. The exact proof path was absent on upstream main, and exact-ID PR search returned no results in the latest read-only audit on 2026-12-04T07:09:44Z. These observations do not replace a fresh pre-publication audit.

## Verified milestone

[Run 47285958434](https://github.com/tharunekam/math-work/actions/runs/47285958434) accepted all **33 research helper declarations** at evidence commit `9d195c4ae22ea31c81f1f9494482cd7c80be3167`.

| File | Audited declarations | SHA-256 |
|---|---:|---|
| MaskComplement.lean | 4 | 4cd83937f4368e69a9aa20afe31abb4b4d2d2ffdfaf2afed5bf84fc198e88382 |
| VegaStructure.lean | 14 | d4e8ae44a7991e84af1b38438726ab08f9903a7a4aebba13c09f1644fe1e3291 |
| VegaCap.lean | 15 | 0990ccddeebb63ac9a608b40939e72dcd343c57fabef87a9ad094614a3dece41 |

The exact commands, working directories, exit codes, complete stdout/stderr, source hashes, manifest, and independent review are in `verification/receipts/47285958434/`. All three commands exited zero with empty stderr and no timeout. The complete stdout retains compiler/linter warnings. Every audited declaration depends only on propext, Classical.choice, Quot.sound.

Runtime: Lean4.33.1, compiler819816b2e0a3bf405af45ae5c7af2491d8f5bee6; Formal Conjectures9097e2f90e66d2f6244209cb1c07f7120d17ec53; Mathlib0df444a360eaa60ab8c11dca51a86af692955474. All nine dependency commits are recorded in the raw result.

These are helper kernel checks, **not** an official `tools/check.sh` acceptance of the claimed theorem. The full source has not met the zero-sorry completion requirement.

## Mathematical results now proved in Lean

The graph uses vertices core0..7 and outer0..7. Q counts each undirected edge twice.

1. Complementary mask/pivot choices are feasible and represent complementary halves. A pair certificate Q(s)+Q(w-s)<=2/25 yields a single-half certificate Q<=1/25.
2. The literal graph is triangle-free and has the exact 41-edge polynomial. A positive integer certificate a=[1,3,3,3,3,1,3,3,7,7,6,7,7,6,1,1] satisfies A*a=21*1 and sum(a)=62. Therefore every normalized weighting has an independent set of weight at least21/62.
3. If every weight is <=1/15, a lighter side of a fixed eight/eight cut and one of two pivots give paired energy <=17/225<2/25.
4. If weights are bounded coordinatewise by a/61, one fixed mask and pivot give paired energy <=287/3721<2/25. The cap vector sums to62/61; it is an upper bound vector, not a normalized weighting.
5. If every weighted neighborhood has mass <=61/180, one of two core-endpoint neighborhoods has mass >=1/3. Filling from two nonadjacent outer vertices gives ordered half energy <=7/180<1/25. The complete Lean conclusion is a feasible mask/pivot witness.

## Precise remaining region

Any failure of the target must satisfy its original nonnegativity, normalization, positivity, orientation, density, independent-set, pair-obstruction, and core-mass hypotheses. The checked lemmas additionally force:

- some vertex weight >1/15;
- some coordinate weight >a_i/61;
- some weighted neighborhood mass >61/180.

The independence maximum is at least21/62 and, by the original hypothesis, below2/5. The three proved regions do not exhaust this residual domain. No valid universal certificate or counterexample has been found.

## Exact experiments and excluded proof routes

`experiments/exact_certificate.cjs` exhausts every feasible mask/pivot for a rational weight vector using BigInt. `experiments/independent_fill.cjs` computes the exact greedy fill over 304 independent-set pairs. `restricted_half.cjs` checks support-restricted halves. These programs provide finite experiments, not universal Lean proofs.

- Uniform weights give minimum ordered half1/32 and minimum pair1/16.
- Regular weights a/62 give minimum half35/961 and pair70/961.
- A uniform induced5-cycle attains half1/25 and pair2/25; it fails several strict hypotheses and is a threshold check, not a counterexample.
- The saved exact bottleneck example defeats a common upper bound on all fill prices, while actual weighted greedy costs give a sparse half.
- The saved unique-maximum-independent-set example defeats always saturating that set; a different independent base succeeds.
- The saved one-core-color example defeats restricting support to the outer gadget plus only one core color class; a mixed-core support succeeds.
- Uniform-optimal cut averaging cannot give per-edge cut probability4/5. Even all cuts have an obstruction on an induced AndrásfaiA4 subgraph.
- Concavity of fixed-mask costs does not justify pushing a bad point to a vertex-deleted boundary.

All these route obstructions concern restricted constructions. They do not refute the target. In particular, they are not claimed to satisfy its universal pair-obstruction hypothesis.

## Continuation

Keep this exact claim, read the saved proof sources and receipts, and attack the residual weighted-cost problem. The 304 greedy-fill family has survived the performed tests but has no universal proof. `candidates/CapEndpoints.lean.inc` is an uncompiled fragment for a rational-cap endpoint certificate; do not treat it as verified.

Before a complete submission, re-fetch upstream main, match the exact target signature, inline or arrange only required Lean files, check zero sorry/admit/custom axioms, and run the unmodified official linter/checker on the clean upstream-based branch. Capture the complete official verdict before marking READY_FOR_PUBLISH, SUBMITTED, or MERGED.

Local scratch execution remains blocked by ENOSPC; actual pinned hosted kernel checks work. No continuously running background proof process or scheduled continuation is installed.
