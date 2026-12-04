# w17: weighted Vega sparse-half research

## Exact target and honest status

Target: [Erdos128.erdos_128.R2.H2.R2.H2.R1.H2.R1.H1.R1.H1](https://lefttosolve.com/p/Erdos128.erdos_128.R2.H2.R2.H2.R1.H2.R1.H1.R1.H1).

Worker branch: `research/math-fleet/w17`.
Status: **IN_PROGRESS; full target unproved, one sorry, NOT_READY for publication.**
This leaf concerns a 16-vertex weighted Vega graph. It is not the full Erdős 128 prize problem.

No upstream PR was created for this target. The exact proof path was absent on upstream main, and exact-ID PR search returned no results in the latest read-only audit on 2026-12-04T08:31Z. These observations do not replace a fresh pre-publication audit.

## Latest actual-import receipt

[Run 47306131211](https://github.com/tharunekam/math-work/actions/runs/47306131211) / job 144949480476 accepted the stronger `RemainingFiveCap → upstream H1` using the actual five canonical source files. The checked worker commit is `5eb5f341eee36249818355cec734e8b4685127ab`, source SHA-256 `7086f65c6d00e949613b62ab2adba231e2cf27ffccc6c6fa2ac2c8b9a8b706de`. All canonical imports built successfully and the conditional theorem had only approved axioms. The updated independent-base assembly is being checked separately.

## Earlier actual upstream import

[Run 47303076438](https://github.com/tharunekam/math-work/actions/runs/47303076438) / job 144939195758 fetched all five canonical files from upstream commit `1a7b35a0e59dee0180f66894ad88426baf98619e`, checked the source blobs and dependency pins, and built the actual root reduction. It then checked `MathFleetCanonicalVega.Residual → _root_.OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H1_R1.H1`, using the worker proof body at `f275ffbdca643b41a0f504886e0bb06e2e6aec21`. Both commands exited zero with empty stderr; the conditional theorem depends on exactly the three permitted axioms. The residual was an explicit parameter, not a proved fact. No official full-target acceptance or upstream PR exists.

## Stronger general vertex theorem

[Run 47306961143](https://github.com/tharunekam/math-work/actions/runs/47306961143) / job 144952327477 verified `degree_weight_fractional`, `degree_weight_mask` and `one_fifth_vertex_mask`. In any finite triangle-free weighted graph of total mass one with every independent set of mass at most 2/5, a vertex of weight at least 1/5 suffices for the required sparse half. More generally, if its weight is a and the total mass of its nonneighbors other than itself is t, then t(a−1/10)≥1/25 suffices. Source SHA-256 `5392ece0a8c631f07febaee6e25f698a744042683c66d2a220133291142e5377`, zero exit, empty stderr and only approved axioms. This strengthens the earlier 17/80 result. The generic independent-base extension and its dispatcher are being checked separately.

## Five upper caps suffice in the mixed-weight region

[Run 47305031505](https://github.com/tharunekam/math-work/actions/runs/47305031505) / job 144947152743 accepted all ten supplementary declarations, including `MathFleetVegaLift.five_cap_sparse` at `dae625cb7d7027e396fb617d9f9937fc5ac6f82f`. In place of all 16 box upper bounds, it retains just the bounds on coordinates 10,12,13,14,15 (42,182,176,16,16 in thousandths). The original coordinate lower vector and normalization suffice otherwise. If a base is too heavy, a trimmed base gives a sparse mask directly. Verified helper scopes now contain 300 distinct declarations. The assembled worker source invokes this stronger result; a conditional actual-import check is separate from proving its remaining premise.

## Previous five-region dispatcher

[Run 47304806498](https://github.com/tharunekam/math-work/actions/runs/47304806498) / job 144944999428 checked `H1_of_remaining` at `ba6b7757d00caecb9aa3b0a91c79f71844e21b3f`. The assembled worker source now dispatches five verified regions. Its only `sorry` is under all the original H1 hypotheses, plus exclusions of the bounded-degree case, heavy vertex, both pentagon criteria, and the three-mask box. The imported-H1 smoke test above established compatibility for the earlier three-region assembly; the five-region dispatcher was kernel-checked on the byte-identical H1 definition. This brings the six helper scopes to 290 distinct audited declarations, in addition to the actual-import conditional smoke test. These figures count declarations, not solved problems.

## Verified regional work: 289 earlier distinct declarations across five runs

[Run 47304145345](https://github.com/tharunekam/math-work/actions/runs/47304145345) / job 144942763722 accepted all 13 declarations of `ThreeMaskLift.lean` at `85c5da4585c53ba89a23b654a34843286d47cf0c`. Its `three_mask_sparse` theorem gives a feasible mask with *strict* ordered energy below 1/25 anywhere in the stated normalized 16-coordinate box; the prior cycle, degree, and P4 polygon criteria do not cover that box. It proves the feasibility of three explicit choices, the literal graph-energy expansions, and the homogeneous moment identity. Source SHA-256 `5232dcb4285608b9c9aa74e5297d3e270f04020121f1ce6e89b5138b74050305`. All names reported only approved axioms; zero exit, empty stderr. The eight-plane projection in `experiments/mask_cells/THREE_MASK_PROJECTION.md` is an independently replayed algebraic extension, not another kernel verdict.

## Verified literal-cycle theorem

[Run 47303153755](https://github.com/tharunekam/math-work/actions/runs/47303153755) / job 144939462225 verified six new declarations at `5cedf1bab9c58ad194a04e0a89e22f1725751ea5`, including `MathFleetC5Incidence.literal_cycle_sparse_mask`. If all five vertices of an induced pentagon have weight at least 9/50 and their complement has total mass at most 1/20, ten explicit masks supply a valid half of ordered energy at most 1/25. Only the standard approved axioms were reported; the command exited zero with empty stderr. This separate result does not prove the mixed-weight case. Exact stdout and source digest are in `verification/receipts/47303153755/`.

An exact integer certificate in `experiments/mask_cells/THREE_MASK_LIFT.md` proves that on a particular normalized box outside the previous cycle and P4 criteria, one of three masks always gives strict energy below 1/25. The independent replay checks all 136 coefficients; the box itself subsequently passed the Lean check above; it is not a global cover.

## Conditional reduction to the mixed-weight case

[Run 47301668607](https://github.com/tharunekam/math-work/actions/runs/47301668607) / job 144934463353 verified the two declarations `shift_mask_energy` and `H1_of_residual` at commit `2825e63ef45d805ee2e691d0d99355be1fa0aa2f`. One `lake env lean` command exited zero with empty stderr, no timeout, and only the three permitted axioms. This proves `Residual → H1` for a definition copied byte-for-byte from upstream, not `Residual`. The worker proof at `proofs/` now imports the actual canonical reduction and confines its single remaining placeholder to the residual case: some weighted degree exceeds 13601/40000, all weights are below 17/80, and every induced cycle violates the verified concentration bound. There is no official full-target receipt or submission. Source and exact logs are in `verification/receipts/47301668607/` (checked source: `helpers/CanonicalResidual.lean`).

## Verified five-cycle theorem

[Run 47300029257](https://github.com/tharunekam/math-work/actions/runs/47300029257), job 144930426280, verified all 78 declarations of the self-contained five-cycle file at commit `11eac847182df63690db231054ef3df7daa78fd2`. Source SHA-256: `d05fc54116abb91bbe950c7bc888898cc26dd0e9c98196cfb3c44f5731337086`. The command exited zero, stderr empty, no timeout; all reported axioms are approved. The theorem `MathFleetC5Incidence.near_cycle_sparse_mask` covers a finite triangle-free graph with an induced C5, independent-set mass at most 2/5, and 13e+6tau<=2/5 (e is bad mass, tau is twin mass outside the literal cycle). It returns a feasible mask and one pivot with ordered energy at most 1/25. The complete proof, including mass clipping, ten-witness averaging, energy estimates and graph integration, passed. These 78 names are distinct from the prior 190. This is not official acceptance of the unrestricted target.

The subsequent conditional check above passed. The residual premise is still unproved. The target remains IN_PROGRESS, one sorry, no PR.

## Verified 190-declaration scope

[Run 47297294457](https://github.com/tharunekam/math-work/actions/runs/47297294457) / job 144921325608 checked commit `27a2c5463b2541d34dd77bb205e6725352c6b7b7`. All seven `lake env lean` commands exited zero, with empty stderr and no timeouts. The kernel reported only propext, Classical.choice, and Quot.sound. The 190 declarations are distinct; compiler warnings, command output, source digests, and individual axiom reports are in `verification/receipts/47297294457/`.

**Proved degree region.** For any nonnegative weighting of the exact 16-vertex graph with total mass one, if all weighted degrees are at most 13601/40000, `MathFleetVegaStructure.degree340025_sparse_mask` constructs the required feasible mask and pivot with ordered energy at most 1/25. Its four branches handle either shortage of the two filler vertices, a negative polynomial gap near the core equality face, or a nonnegative gap with both filler capacities sufficient. This improves the previous 17/50 cell. Independently, the 17/80 heavy-vertex result, all three cap profiles, all 16 coordinate identities, the generic paired rounding theorem and the independent-fill identity are checked. None is a proof of the unconstrained H1 target.

**Next region.** A distinct ten-mask averaging construction near any literal induced five-cycle is in the research checker. Exact finite replay covers 158 cycles/1,580 profiles. The stronger scalar threshold 13e+6tau<=2/5 uses bad mass e and twin mass tau outside the five literal vertices. The full generic statement and construction are checked separately from the 190-declaration milestone. Some near-blowups with substantial split twin mass lie outside this criterion. No full-domain certificate, official H1 receipt, or upstream PR exists.

## Previous verified milestone

[Run 47293050088](https://github.com/tharunekam/math-work/actions/runs/47293050088) accepted all **79 research helper declarations** at evidence commit `f2450efa1387b7e7b82d7f78f3f53d5f56b8f793`.

| File | Audited declarations | SHA-256 |
|---|---:|---|
| MaskComplement.lean | 4 | 4cd83937f4368e69a9aa20afe31abb4b4d2d2ffdfaf2afed5bf84fc198e88382 |
| VegaStructure.lean | 23 | c1b514d349ed3fe8070bd9b31e588dc5dc8ad485115ce086c409578b2fb8573b |
| VegaCap.lean | 19 | 9b1acf4f748781b8ef5315132a3cf4263442475854463294138960d67b37c2f2 |
| VegaDegree34.lean | 27 | a3f4e52a76554b716ea35025b2b2004f2212728e567235e60888436d5ce69097 |
| HeavyVertex.lean | 2 | fcf0f3712ead39cccbf6ee5340bc4b7e4dc98885dd3f5d1704ed3127a782e050 |
| FractionalRounding.lean | 4 | 278e1931bee86ee3e51bbb86e1524090e985ac455ef0601920cb4bf6312ed66b |

Complete commands, working directories, exit codes, stdout/stderr, hashes, and dependency pins are in `verification/receipts/47293050088/`. All six commands exited zero with empty stderr and no timeout. Compiler/linter warnings are preserved. Every audited declaration uses only propext, Classical.choice, Quot.sound.

Runtime: Lean4.33.1, compiler819816b2e0a3bf405af45ae5c7af2491d8f5bee6; Formal Conjectures9097e2f90e66d2f6244209cb1c07f7120d17ec53; Mathlib0df444a360eaa60ab8c11dca51a86af692955474. All nine dependency commits are recorded in the raw result.

These are research helper checks, not an official `tools/check.sh` acceptance of the original H1. The exact target remains unproved with one sorry.

## Mathematical results now proved in Lean

The graph uses vertices core0..7 and outer0..7. Q counts each undirected edge twice.

1. Complementary mask/pivot choices are feasible and represent complementary halves. A pair certificate Q(s)+Q(w-s)<=2/25 yields a single-half certificate Q<=1/25.
2. The literal graph is triangle-free and has the exact 41-edge polynomial. A positive integer certificate a=[1,3,3,3,3,1,3,3,7,7,6,7,7,6,1,1] satisfies A*a=21*1 and sum(a)=62. Therefore every normalized weighting has an independent set of weight at least21/62.
3. If every weight is <=1/15, a lighter side of a fixed eight/eight cut and one of two pivots give paired energy <=17/225<2/25.
4. If weights are bounded coordinatewise by a/61, one fixed mask and pivot give paired energy <=287/3721<2/25. The cap vector sums to62/61; it is an upper bound vector, not a normalized weighting.
5. If every weighted neighborhood has mass <=61/180, one of two core-endpoint neighborhoods has mass >=1/3. Filling from two nonadjacent outer vertices gives ordered half energy <=7/180<1/25. The complete Lean conclusion is a feasible mask/pivot witness.

6. The previous degree region extends to **every weighted neighborhood <=17/50**. The proof uses normalized degree deficits p>=0 with sum p=1, exact linear coordinates for six outer weights, and a cubic certificate. After subtracting a square times a nonnegative linear form, all 4096 symmetrized coefficient cases are nonnegative. A generic cubic-sum argument proves the sum of two proportional-fill costs <=2/25. A verified weighted two-slot greedy lemma turns the better fractional construction into the exact feasible mask/pivot witness. This theorem needs only nonnegative weights, total weight one, and the degree bound.

7. Generic rounding preserves the total mass, bounds 0<=s<=w, and does not increase ordered edge energy, while reducing to a mask and one pivot. The transfer identity and the finite coordinate-count induction are kernel checked, including zero capacities.
8. In every finite triangle-free graph with nonnegative normalized weights and every independent set of mass <=2/5, a vertex of weight >=17/80 yields a sparse fractional half and then a feasible mask. If x is the heavy weight and M the mass of its nonneighbors excluding itself, then M>=3/5-x and Q(s)M<=(1/2-x)^2(2/5-x). The proved bound is Q(s)<=7935/198400<1/25.
9. Another explicit cap vector, 3*[1,3,1,1,3,1,3,3,5,5,6,5,5,6,1,1]/146, admits a paired-mask certificate <=423/5329<2/25. It covers a region around the equality point of the two-base cubic certificate.

The standalone integer coefficient program and its exact output are saved as `experiments/degree34_certificate.js` and `experiments/degree34_certificate.json`. Lean independently checks the finite inequalities; the JavaScript calculation is not used as a trusted oracle.

## Precise remaining region

Any failure of the target must satisfy its original nonnegativity, normalization, positivity, orientation, density, independent-set, pair-obstruction, and core-mass hypotheses. The checked lemmas additionally force:

- some vertex weight >1/15;
- some coordinate weight >a_i/61;
- some weighted neighborhood mass >17/50;
- every vertex weight <17/80;
- some coordinate exceeds the additional boundary cap vector.

The independence maximum is at least21/62 and, by the original hypothesis, below2/5. The proved regions do not exhaust this residual domain. No valid universal certificate or counterexample has been found.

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

- The complete-outer-shore plus arbitrary core family also fails for SINGLE halves: weights [3,1,3,3,1,3,3,3,3,3,4,3,3,4,0,0]/40 have restricted minimum39/800>1/25. The unrestricted minimum is1/40 and paired minimum1/16. Exact exhaustive results are in experiments/outer_core_single_obstruction.json.
- The exact degree341/1000 example in `experiments/degree34_capacity_obstruction.json` shows that the two fixed bases used in the degree17/50 proof need extra filler capacity immediately above that region. Its full exhaustive checker still finds sparse halves and pairs.
- Extending the heavy-vertex proportional construction to all independent prefixes, using only the common independence ceiling, fails even at uniform weights. The minimum coarse bound over all feasible prefixes is425/7680>1/25; this only rules out that coarse universal bound.

## Continuation

Keep this exact claim, read the saved proof sources and receipts, and attack the residual weighted-cost problem. Current parallel work is a complete degree13601/40000 stability cover. Its exact BigInt tensor/capacity generator and output are saved in experiments/degree340025_certificate.*, and root independently reproduced all checks. The new cover is not yet a Lean theorem. Its capacity-profile cap fragments are being checked. The 304 greedy-fill family has survived the performed tests but has no universal proof. `candidates/CapEndpoints.lean.inc` is an uncompiled fragment for a rational-cap endpoint certificate; do not treat it as verified.

Before a complete submission, re-fetch upstream main, match the exact target signature, inline or arrange only required Lean files, check zero sorry/admit/custom axioms, and run the unmodified official linter/checker on the clean upstream-based branch. Capture the complete official verdict before marking READY_FOR_PUBLISH, SUBMITTED, or MERGED.

Local scratch execution remains blocked by ENOSPC; actual pinned hosted kernel checks work. No continuously running background proof process or scheduled continuation is installed.


## 2026-12-04 08:16 UTC candidate checkpoint

Run 47294939824 at 8d3621f332ab5a8ec391e7228fa06d92465e2013 accepted the three new deficit340025 helpers but failed two Fin-index simplifications in the stability module and four finite-mask sum normalizations in the cap module. The exact stdout, exit codes, and receipt are archived. This checkpoint repairs those concrete failures, factors the finite mask sums before expanding parameterized caps, and adds the full 16-coordinate stability bridge, 38 cap-lifting lemmas, paired fractional rounding (5 lemmas), and independent proportional filling (3 lemmas). These new sources are candidates pending a clean kernel run; the latest wholly clean milestone remains 79 declarations at f2450efa1387b7e7b82d7f78f3f53d5f56b8f793. The target still has one sorry and is not ready for submission.

An independent exact integer replay of proportional-two-filler-obstruction.js matches its complete JSON receipt. It excludes the restricted family with maximal independent bases and at most two independent filler vertices: all 152 feasible candidates exceed 1/25 at the recorded rational weighting. A three-vertex independent filler gives 424646/17000000, below 1/25, so this is only a method obstruction, not a counterexample to the target.
