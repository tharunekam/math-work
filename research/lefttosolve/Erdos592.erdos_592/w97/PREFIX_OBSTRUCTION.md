# An induced subdivision inside an ordinal counterexample

**Proposition.** Let α = ω^β exceed ω and suppose α ↛ (α, 3)². For every countable triangle-free graph H, there is a triangle-free graph on the canonical well-order α which contains an induced copy of H below the element of rank ω and has no independent subset of order type α.

**Proof.** Choose a triangle-free graph G on α with no independent subset of order type α, using the negative partition relation. Let P consist of the elements below rank ω. Inject the vertices of H into P. On P replace the original edges by exactly the edges of H under this injection, and leave unused vertices isolated. Delete all edges between P and its complement. Keep the original edges of G on the complement. These choices give an induced copy of H. A triangle would have to lie entirely inside the copy of H or entirely in the unchanged complement, both of which are triangle-free.

Let I be independent in the resulting graph. Its tail I ∖ P is independent in G, so its order type δ is less than α. Its initial part I ∩ P has order type η at most ω, hence less than α. As P is an initial segment, the order type of I is η + δ. Additive indecomposability of ω^β gives η + δ < α. This proves the assertion.

**Application.** Specker's negative theorem supplies the hypothesis for α = ω³. Take H to be the graph whose vertices are the branch vertices of a countably infinite clique and one distinct midpoint for each unordered pair. The two branch endpoints of each pair are joined only to their midpoint in this incidence graph. It is countable and bipartite, hence triangle-free. Its induced occurrence in a triangle-free graph therefore coexists with failure of the ordinal partition relation. The two color classes of this copy have order types at most ω. A proof that the image of a bipartite graph has full order type α would give an independent set of that order type by finite vertex indivisibility of α. A countable embedding by itself supplies no such bound. The example addresses a single induced occurrence and does not decide the three-summand case or the strength of a hereditary occurrence condition.

**Sources.**

- E. Specker, “Teilmengen von Mengen mit Relationen,” *Commentarii Mathematici Helvetici* 31 (1957), 302–314. [Paper](https://doi.org/10.1007/BF02564361)
- The ordinal and graph conventions and the finite-exponent negative theorem are those of the W19 port of the accepted Erdős 590 proof. [Original accepted Lean source](https://github.com/lefttosolve2/open-math-agents/blob/cee0a6c644be72d5a27c43f1c6a17e1dde067a92/proofs/Erdos590.erdos_590.variants.ge_three_false.lean)
- The concrete subdivision uses W19's branches indexed by natural numbers and edges indexed by pairs (i,d) with endpoints i and i+d+1. [W19 subdivision](https://github.com/tharunekam/math-work/blob/7303d82acc75f331a6d3dc1cbd799ba312f70c2f/research/math-fleet/workers/w19/runs/20261204T0609Z-erdos592/lean/W19CliqueSubdivision.lean)
