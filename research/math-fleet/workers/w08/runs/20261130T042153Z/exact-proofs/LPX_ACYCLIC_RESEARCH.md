# Exact candidate: acyclic directed-path transversal

The candidate is `opg-stable-set-meeting-all-longest-directed-paths.R2.H1` in shard w08. It asks for a stable set meeting every longest directed path in every acyclic digraph on `Fin N`, for all natural N. The exact source pin and hashes are in `LPX_ACYCLIC_RESEARCH.json`.

## Ordinary proof

Choose the set of all vertices with no incoming arc. This set is stable because an arc from one of its vertices to another would contradict the latter vertex's defining property.

Let p be a longest directed path. Its first vertex must be a source. Otherwise choose an incoming arc u → p(0). For each index i, following this initial arc and then the first i arcs of p gives a positive-length directed walk from u to p(i). If u already occurred on p, that walk would be a directed cycle, forbidden by acyclicity. Thus u lies outside p. Prepending u gives an injective directed path with one more arc, contradicting maximality. Hence p(0) belongs to the chosen stable set, uniformly for every longest path.

The argument includes a path with zero arcs. It also introduces no nonempty-vertex assumption: on an empty graph, the conclusion about any proposed path is vacuous.

## Exact Lean representation and API route

The same-repository statement defines `IsDirectedPath D p` as injectivity of `p : Fin (n+1) → V` together with `D.Adj (p i.castSucc) (p i.succ)` for each `i : Fin n`. The desired positive transitive walk is obtained by `Fin.induction`, whose successor premise has exactly those castSucc/succ indices. `Relation.TransGen.single` supplies the incoming edge; `Relation.TransGen.tail` appends each path edge.

`Fin.cons_injective_of_injective` proves the prepended path is injective once its first vertex is outside the old range. A `Fin.cases` split establishes adjacency at index zero and at successor indices. The identities needed are the ordinary reductions of `Fin.cons_zero`, `Fin.cons_succ`, and castSucc/succ. The bound in the original H1 then yields `n+1 ≤ n`.

Primary API references:

- https://leanprover-community.github.io/mathlib4_docs/Init/Data/Fin/Lemmas.html#Fin.induction
- https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Fin/Tuple/Basic.html#Fin.cons_injective_of_injective
- https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#Relation.TransGen

## Existing coverage and limitation

At the inspected main commit, there is no proof file under this root and no child reduction below R2.H1. The alternative R1 reduction has only `H1`, `H2`, and `main` as public declarations, with twelve private helper lemmas. Those helpers include Richardson's theorem for digraphs with no odd cycle and the kernel absorption argument, so they already cover this acyclic special case mathematically. They do not constitute a registered exact solution of R2.H1, and both R1 core hypotheses remain unresolved.

The coordinator explicitly approved proceeding with a concise direct proof of the unclosed catalog obligation while stating this existing coverage. No new mathematical theorem or solution of the full Laborde–Payan–Xuong conjecture is claimed. R2.H2, the cyclic case, remains open. This document is only the source/proof-plan audit; implementation and exact-byte compilation await the legitimate target lease and live collision check.
