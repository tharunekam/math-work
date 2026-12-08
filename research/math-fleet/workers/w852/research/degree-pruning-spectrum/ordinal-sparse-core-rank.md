# Least transfinite sparse ranks outside a stable degree core

Subsidiary W852 Erdős 601 research, not a solution of the registered root. This extends the existing natural-rank characterization to arbitrary ordinals and nonempty terminal cores. The Lean file is a candidate pending native acceptance.

Let V be any vertex set, N(v) its possibly directed neighborhood, κ any cardinal, L₀=V, L_{α+1}={v∈Lα: |N(v)∩Lα|≥κ}, and Lλ=⋂_{α<λ} Lα at limits. A proposed core C is stable if |N(v)∩C|≥κ for each v∈C. An ordinal assignment f outside C is sparse when for each v∉C,

    |N(v) ∩ (C ∪ {w∉C : f(w)≥f(v)})| < κ.

No symmetry, raylessness, regularity, or cardinal-arithmetic assumption is required.

**Theorem.** Any such assignment certifies C as the terminal core. For all α,

    C ⊆ Lα ⊆ C ∪ {v∉C : f(v)≥α}.

Thus Lδ=C for δ=sup_{v∉C}(f(v)+1), and at every later stage. Conversely, given the actual stable core C, each last surviving ordinal r(v) outside C is an admissible sparse rank, pointwise least among all such ranks, giving exact equality in the display at every stage. In particular the first stabilization stage is exactly sup_{v∉C}(r(v)+1), zero for empty complement.

**Proof.** Induct on α. The core survives every stage because each vertex has sufficiently many neighbors inside the core. For the other inclusion the zero case is automatic. At a successor α+1, suppose v∉C survives and f(v)≤α. Every surviving neighbor in Lα lies in C or has rank at least α, hence at least f(v). Sparseness contradicts the κ surviving neighbors required for survival at α+1. At a limit λ, if f(v)<λ then f(v)+1<λ; the induction hypothesis there contradicts survival at λ. For δ as above no vertex outside C survives. Stability prevents later loss.

For a known terminal core, each vertex outside it has a least loss stage by well-ordering. That stage cannot be zero because L₀=V, nor a limit by the intersection rule. It is a successor r(v)+1. Antitonicity gives v∈Lα iff α≤r(v), and failure to survive the next stage gives the sparse inequality at stage r(v). Applying the upper-bound assertion to the actual last surviving stage proves pointwise minimality for every other sparse assignment. If stabilization occurred earlier, the recursion would be constant thereafter, contradicting a later loss. This proves the supremum formula.

There is also a purely local necessary and sufficient certificate for an exact profile in addition to sparseness: every outside vertex v must have at least κ neighbors in C∪{w∉C:f(w)≥β} for every β<f(v). Necessity follows from survival at β+1. Sufficiency follows by transfinite induction: rank above β gives sufficient successor degree, rank β forces deletion by sparseness, and at a limit the rank upper sets intersect exactly.

The existing bounded-degree fixed-point theorem with μ=max(ℵ₀,|V|) guarantees a stable core. For rayless graphs and infinite thresholds it is empty. This gives the least ordinal upward-sparse rank and exact exhaustion bound.

## Finite independent regression

The companion program enumerates all directed relations including loops on 1–4 labeled vertices, all integer thresholds 0 through n+1. It tests exact layer and rank/core conditions, and on up to three vertices enumerates all alternative rank assignments in {0,…,n−1,∞}. Executed results:

- 395,846 graph/threshold cases
- 1,976,524 exact layer comparisons
- 970,551 outside-vertex rank conditions
- 610,127 core-vertex conditions
- 164,428 alternative assignments, 30,736 admissible
- zero failed assertions

This regression does not replace the transfinite proof or native checker.
