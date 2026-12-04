# Erdős552(ii): verified research checkpoint

## Outcome and exact scope

The original cash-prize problem remains **unproved and undisproved**. This checkpoint contains seven supporting Lean modules with 66 declarations checked successfully. No root proof, official root-checker acceptance, submission PR, upstream merge, or prize claim is asserted. Worker status remains IN_PROGRESS.

The exact target asks whether, for every real c>0, infinitely many natural n satisfy

R(C4,K1,n) ≤ n + sqrt(n) − c.

The target was pinned from FormalConjectures commit9097e2f90e66d2f6244209cb1c07f7120d17ec53. The parent proof file is `proofs/Erdos552.erdos_552.parts.ii.lean`; no such submission has been prepared because the global argument is missing.

## Kernel-verified supporting results

The exact verified source commit is `f8f2642b8a5e651c6df6e51b63812c8982f8730f` on `tharunekam/math-work:research/math-fleet/w18`.

| Module | Checked declarations | Role |
|---|---:|---|
| W18Counting | 9 | Four-cycle/common-neighbor criterion; local and global two-path counts; minimum-degree Moore bound. |
| W18Regularity | 9 | Exact degree bands; regularity below d²; local and total degree-excess budgets. |
| W18Extension | 9 | At most two old neighbors in a diameter-two extension; quadratic lower bound on the number of new vertices. |
| W18Bridge | 12 | Exact star/complement thresholds; finiteness and monotonicity of actual graphRamsey; graph witnesses in both directions. |
| W18Defect | 9 | A²+E=D+J; exact local excess identity; regular defect degree; regular commutation and nonregular commutator. |
| W18Sidon | 11 | Strong-Sidon sum graphs, exact degree formula, and a conditional disproof from a uniform all-orders Sidon family. |
| W18AllOrders | 7 | Exact equivalence between the negation of the original infinitude statement and uniform dense C4-free graphs at all sufficiently large orders. |

The successful run is [CI47284446108](https://github.com/tharunekam/math-work/actions/runs/47284446108). All seven compiler commands returned0 with no warnings. Every printed axiom list is contained in `propext`, `Classical.choice`, `Quot.sound`. The lexical screen found zero `sorry`, `admit`, custom `axiom`, or `native_decide`. Source hashes match the current checked-in files and the archived sources. Lean is4.33.1 (commit819816b2e0a3bf405af45ae5c7af2491d8f5bee6); Mathlib is0df444a360eaa60ab8c11dca51a86af692955474.

`verification/ci-run3-helper-receipt.json` gives every exact command, environment path, package commit, source hash, exit status, duration, and axiom check. `verification/ci-run3-artifact.zip` preserves full stdout and exact checked sources; its SHA256 is0e3f9dd4f72f5357ee121106f6249cf804f21bcb0e0d3f8d65cb343e98d37550. This is a research-helper kernel check, not the official OMA root checker.

## The remaining global obligation

`W18AllOrders.UniformDenseGraphs` says that there are natural constants c,N0 such that, for every N≥N0, a C4-free simple graph on Fin N has every degree at least Nat.sqrt N−c. The verified theorem

`W18AllOrders.not_erdos552ii_iff_uniform_dense_graphs`

proves that this property is equivalent to the negation of the exact original infinitude assertion. It establishes neither side. Therefore the remaining work is genuinely global: construct such graphs at every sufficiently large order, or prove that no fixed additive constant can work. A sparse family at prime-power orders cannot settle this obligation.

The Sidon module gives a sufficient construction route, but its all-orders family is an explicit, unproved hypothesis. It is not an axiom and has not been instantiated. The degree/excess and matrix modules give unconditional necessary constraints for any proposed counterexample graph.

For N=d(d−1)+1+r and excess e(v)=deg(v)−d, the exact local identity is

deg_E(v)+(d−1)e(v)+sum_{u adjacent to v} e(u)=r.

For irregular graphs the additional exact identity is

(AE−EA)(v,w)=(deg(v)−deg(w))(1−A(v,w)).

The original desired saving c corresponds to r/d approximately2c+2 through2c+4. Fixed-small-r classifications do not reach this range. Regularity, bipartiteness of E, and completion to a projective plane are not available assumptions.

## Recorded construction and reduction barriers

The following deductions are proved on paper, with assumptions and limitations in the named notes. Except for the extension barrier already in Lean, they are not presented as formal theorems.

- Pure extension of an intact diameter-two graph cannot add a small high-minimum-degree component. Vertex deletion from polarity graphs loses too much degree when the deletion/order-gap ratio is unbounded. Mixed replacement needs a quantified rebuilding budget. See `notes/CONSTRUCTION_BARRIERS.md`.
- General incidence structures require near-total reciprocity before symmetrization can preserve C4-freeness at the required density. Standard products, covers, and unrestricted random C4-free processes do not provide the needed all-orders graph family. Small deletion of an odd-order polarity graph leaves it C4-saturated. See `notes/GLOBAL_DESIGNS.md`.
- Genuine group-homomorphic relabeling, bounded-size trades across an unbounded upward gap, and target-affine collision repair do not yield a uniform Singer interpolation. Canonical lifts have an exact difference-set closure condition. Arbitrary nonlinear relabeling with an unbounded number of trades remains outside these obstructions. See `notes/SIDON_RELABELING_BARRIERS.md`.
- The inspected stability/completion theorems require edge closeness, full lines, exact orders, or transitive parallelism that the minimum-degree hypotheses do not imply. Naive deletion of excess points creates quadratically many short neighborhood rows, beyond the linear number of rows that may be discarded in the completion criterion. See `notes/STABILITY_COMPLETION_AUDIT.md`.

These are limitations of approaches, not a proof of the conjecture. The primary-source statements and conjectural boundaries are cited in the corresponding notes. Existing upstream reduction work and w07's numerical non-entailment certificate remain acknowledged and untouched.

## Operational state

The independent w18 claim is recorded in the agent-operations registry. Renew or transfer it only through fresh snapshots and the guarded planner. All source/research/CI changes stay on this worker branch. The submission fork and upstream main have not been modified by this research run. Continue the global argument from these verified lemmas; do not count additional standard helper lemmas as resolution of the root target.
