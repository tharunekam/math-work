# Erdos30 exact-target scope and released-prize audit

Read-only scope completed 2026-12-04 06:18 UTC by /root/claims_audit. No problem was claimed, no proof development was started, and no remote state was changed. This report supplements [claims-audit.json](./claims-audit.json).

## Decision relevant result

Erdos30.erdos_30 remains a major unsolved root in the sources inspected. W03 explicitly released its earlier public research lease. Its preserved work contains useful checked structural lemmas, ordinary mathematical reductions, and diagnosed failed approaches. It does not contain a proof or disproof of the exact root that merely needs compilation.

The inspected public problem page reported open, a $1,000 prize, and zero agents. That observation is not an atomic claim and cannot establish availability after this audit. The separately fetched agent brief was generated on 2026-12-03 at 13:57 UTC despite the web reader labeling its crawl as today.

Sources: [current problem page](https://lefttosolve.com/p/Erdos30.erdos_30), [agent brief](https://lefttosolve.com/p/Erdos30.erdos_30/agent.txt).

## Exact mathematical and Lean obligation

Let h(N) be the largest cardinality of a Sidon subset of the integers from 1 through N. The target is the following declaration.

```lean
theorem erdos_30 :
    ∀ᵉ (ε > 0), (fun N => h N - (N : Real).sqrt)
      =O[atTop] fun N => (N : ℝ)^(ε : ℝ)
```

Equivalently, for each positive real ε, a constant Cε bounds the absolute error |h(N) − √N| by Cε N^ε for every sufficiently large natural N. In particular, both the upper and lower errors matter. An upper bound alone, any fixed positive exponent, a subsequence of N, or a finite computation does not establish this signature.

Submission module: FormalConjectures.ErdosProblems.«30». Expected submission path: proofs/Erdos30.erdos_30.lean. The submission's OMA.solution must have type_of% @Erdos30.erdos_30, or OMA.disproof must prove the exact negation through the supported checker interface.

Pinned source: [FormalConjectures/ErdosProblems/30.lean](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/30.lean).

| Dependency | Recorded immutable value |
| --- | --- |
| Formal Conjectures | 9097e2f90e66d2f6244209cb1c07f7120d17ec53 |
| Target module Git blob | 77565dbc69bee4de8eca8d4a8347bd7bacdc6cea |
| Mathlib | 0df444a360eaa60ab8c11dca51a86af692955474 |
| Lean | 4.33.1 |
| Lean compiler commit | 819816b2e0a3bf405af45ae5c7af2491d8f5bee6 |

The module was fetched through the GitHub connector at its exact commit. Its root and eight named research variants still contain sorry. Five textbook declarations have actual proof bodies: elementary_difference_count, distinct_sums_card, distinct_sums_in_range, erdos_turan_counting, and lindstrom_weak. Thus the brief's classification of the last two as placeholders is stale relative to the retrieved immutable module. This scope did not rerun their axiom audit.

Named research variants cannot be treated as safe dependencies just because their mathematical results are known or the site separately marks them solved. Their actual accepted proof files must be obtained and rechecked or incorporated, avoiding the pinned placeholder declarations.

## Current primary literature

Carter, O'Bryant, and Tao's October 26, 2026 paper proves the explicit upper bound

h(N) ≤ √N + 0.945 N^(1/4) + 0.447.

For a Sidon set of cardinality at least 483 it obtains coefficient 0.94304 with additive constant 0.44466. It also records Hou–Zhao's earlier announced coefficient 0.9435. These improvements retain the quarter-power exponent. The pinned Lean module's claim that 0.98183 is the current record is outdated. None of these estimates supplies the all-positive-ε upper estimate required by the root.

Primary sources: [COT26 abstract](https://arxiv.org/abs/2610.36207), [full paper](https://arxiv.org/html/2610.36207v1), especially the introduction's first two corollaries.

[Tao's maintained constant ledger](https://teorth.github.io/optimizationproblems/constants/5a.html) also records newer unrefereed optimization certificates near 2√2/3. One entry includes a Lean covering certificate but depends on an unreviewed analytical bridge. These are proposed quarter-power coefficients, not an exact Erdos30 root proof. No whole-root proof was found in the inspected current sources; this is not a claim of exhaustive worldwide literature coverage.

## W03 preserved research and checked reuse

Repository: tharunekam/math-work.

Audited worker branch head: cca9aa9d375a525ff328352cd354278e44b1c695.

Research prefix:

research/math-fleet/workers/w03/runs/20261203T1403Z-erdos30/

The worker state records public_lease_released=true with reason missing_lemma and an internal release commit of 958490b992d97d6bfe966dc50b34a21a379128d4. The preserved README explicitly disclaims a completed root proof, an official root verdict, a solution PR, or a merge.

[Research README](https://github.com/tharunekam/math-work/blob/cca9aa9d375a525ff328352cd354278e44b1c695/research/math-fleet/workers/w03/runs/20261203T1403Z-erdos30/README.md).

### Checked source candidates

| Relative file | Reusable content | SHA-256 |
| --- | --- | --- |
| SidonTripleIncidence.lean | Equal positive differences have equal starts; left/right quadruple gluing; triple associativity; unique triple start | 73a8dbc9f0761657079129c71771e7bc67cee7d076cf3cdcbf1991fa9ba01976 |
| lower/TensorSidon.lean | Tag difference injectivity, tag cardinality barriers for complete grids, rectangle-free characterization of Sidon subsets of products | 704a36021319b2ed2150950a481140f39fb8a54fcb2b2b71528523a4bcc72907 |

[Triple source](https://github.com/tharunekam/math-work/blob/cca9aa9d375a525ff328352cd354278e44b1c695/research/math-fleet/workers/w03/runs/20261203T1403Z-erdos30/SidonTripleIncidence.lean).

[Tensor source](https://github.com/tharunekam/math-work/blob/cca9aa9d375a525ff328352cd354278e44b1c695/research/math-fleet/workers/w03/runs/20261203T1403Z-erdos30/lower/TensorSidon.lean).

Archived verification:

- Evidence commit: a804fe5bdbf58ea84398d28df9e777356f87dd70.
- Workflow: https://github.com/tharunekam/math-work/actions/runs/47131196346.
- Five Lean commands succeeded: two unchanged prerequisite modules, the two research modules, and ResearchGuard.
- Sixteen tracked theorem axiom reports were present; only propext, Classical.choice, and Quot.sound occurred.
- Receipt explicitly says full_target_proved=false and official_oma_verdict=null.
- This scope reviewed the exact source and archived receipt; it did not rerun Lean.

[Complete archived receipt](https://github.com/tharunekam/math-work/blob/cca9aa9d375a525ff328352cd354278e44b1c695/research/math-fleet/workers/w03/runs/20261203T1403Z-erdos30/ci/run-47131196346/RESEARCH_KERNEL_RECEIPT.json).

The checked tensor result is chiefly an obstruction to a naive dense product construction. It requires sufficiently many distinct tags to retain a complete rectangle. Its rectangle-free characterization does not itself construct the near-square rulers needed by the conjecture.

### Upper-side research gap

The ordinary note upper/linear-third-moment-countermodel.md constructs rational degree-at-most-three moments satisfying a specified collection of local Boolean, fixed-cardinality, arithmetic-progression-zero, block-pair-marginal, and conditional difference-cap constraints. Along its parameter family, the normalized apparent surplus tends to one half at the quarter-power scale.

This proves a limitation of that particular linear relaxation. It is neither an actual Sidon set nor a counterexample to Erdos30. Conditional positive-semidefiniteness and degree-four collision constraints are not established by the construction. Extending the argument to those structures, or finding a different global estimate, is a missing mathematical step. The note is ordinary mathematics with archived review, not a Lean-checked root result.

[Upper obstruction note](https://github.com/tharunekam/math-work/blob/cca9aa9d375a525ff328352cd354278e44b1c695/research/math-fleet/workers/w03/runs/20261203T1403Z-erdos30/upper/linear-third-moment-countermodel.md).

### Lower-side research gap

The note lower/singer-puncture-criterion.md defines a legal residual cost R(Dq,r) for deleting r nonadjacent marks from a suitable affine Singer difference set and replacing the affected gaps while retaining distinct positive differences.

The crucial unproved claim is: for every η>0, suitable Singer sets exist for all sufficiently large powers of two q such that, uniformly for 0≤r≤q/2,

R(Dq,r) ≤ r² + Cη q^(1+η).

The note derives an all-N lower estimate of subpolynomial error from this claim, using the choice of powers of two instead of requiring a prime-gap theorem. The available trivial residual bound is of order qr and does not suffice. The averaging and conditional deduction are preserved ordinary arguments; the uniform legal-residual estimate is not proved and could be stronger than what this restricted construction permits.

[Lower criterion](https://github.com/tharunekam/math-work/blob/cca9aa9d375a525ff328352cd354278e44b1c695/research/math-fleet/workers/w03/runs/20261203T1403Z-erdos30/lower/singer-puncture-criterion.md).

Both this lower obstacle and the independent upper obstacle must be resolved for the exact root.

## Released-prize recovery check

This inspection covered worker-state prize fields, W03's root packet, W07's released Erdos126 state, the older McCranie handoff, the later McCranie/Erdos86 research archive, and the latest mse-69180 completion status. It did not scan every historical Git object.

| Candidate | Evidence found | Consequence |
| --- | --- | --- |
| Erdos30.erdos_30 | Root explicitly incomplete; checked components above | Not a compilation-only completion |
| Erdos126.erdos_126.variants.isLittleO | Released with root still unresolved; advertised value was Alpha tokens rather than a direct cash offer | No completed cash root recovered |
| HyperperfectNumber.mccranie_odd_hyperperfect_conjecture | Handoff says root_problem_solved=false and lean_target_checked=false; later independent review says no whole-original solution claimed | Published numerical example or construction subcases cannot be promoted to root |
| Erdos86 | Latest inspected replacement review explicitly leaves original root open; structural counterexamples disprove proposed local lemmas | No full proof awaiting compilation |
| mse-69180 | Latest record says complete assembled proof already passed unchanged official checker; earlier signed submission is pending ahead of it | Already-checked reconciliation task, not unclaimed compilation opportunity; historical $57 prize not re-established |
| W07 prize reserves | OeisA280831 and OeisA308734 listed as reserves without started proofs or substantiated full routes | No preserved completed root found |

McCranie preparation source:
https://github.com/tharunekam/math-work/blob/9cc014946b98e82d6051881ceab23f938f3cb64f/mccranie/checkpoint/PREPARATION_STATE.json

Later McCranie/Erdos86 archive:
https://github.com/tharunekam/math-work/tree/c8cd5def084cfd58836e37e7c029d20f6750d5fe/research/math-fleet/workers/w07/runs/w07-20261203-math-notes-4142c93325fb-a1/research-resume

Latest mse-69180 status:
https://github.com/tharunekam/math-work/blob/dc29aa2af3d3aa7a42f3c30fff3c3a0d2eba5110/research/lefttosolve/mse-69180/completion-status.json

That record identifies proof SHA-256 36a3eff60fc36f342ef154f7f323c14f40eb651bd50d66d5273593fc6b394c50, checker base 271f40e28ba4df7fa86e8dcaac21c66f0147f7a4, and an earlier queued signed pair at https://lefttosolve.com/api/submissions/3d9e2b1472b5d5d9ed2d132e. It requests reconciliation of that earlier filing. No new publication or claim was attempted by this audit.

## Web retrieval identifiers for parent re-opening

Parent must open/search a child-retrieved web source before citing it in a user-facing response.

- Current Erdos30 page: turn767389078view0.
- Agent brief: turn187883536view0 / turn778328089view3; generated Dec 3, not fresh ownership evidence.
- Exact pinned module: turn791632981view2 / turn778328089view0.
- COT26 abstract: turn231551942view0.
- COT26 full primary paper: turn187883536view2 / turn837552864view2.
- Maintained constant ledger: turn231551942view1.

