# W18Bridge source review

## Scope

`lean-work/W18Bridge.lean` is a candidate research-helper module for the actual
`SimpleGraph.graphRamsey` and `completeBipartiteGraph` definitions used by Erdős
552(ii). It does not prove the open root theorem, and no upstream submission is
requested for these helpers. The specialized star/complement criterion is already
proved in upstream reduction R2.H1, credited to @ivillar. That earlier source was
read and preserved in this audit folder so the existing result is not mistaken
for new work.

## Mathematical review

1. **A star is equivalent to one sufficiently large neighborhood.** The proof uses
   Mathlib's complete-bipartite containment characterization. The side of size one
   selects the center, and the other side selects the required neighbors. This is
   non-induced containment, so additional edges among leaves are permitted.
2. **Complement criterion.** For each vertex, degree in the complement is
   `card V - 1 - degree G v`, with `degree G v < card V`. Consequently a complement
   star with n leaves is equivalent to a vertex satisfying `degree G v + n < card V`.
   Its negation is the universal inequality `card V <= degree G v + n`.
3. **Upward closure.** Restrict a coloring on M vertices to an injected set of N
   vertices. Mathlib's induced embedding of the restriction transfers the first
   color, and `Embedding.complEquiv` transfers the complement. Both branches
   preserve injectivity and non-induced graph copies.
4. **Finiteness is proved, not presumed.** On `2*n+2` vertices, absence of the
   complement star would force minimum degree at least `n+2`. The C4-free Moore
   bound from W18Counting then gives `(n+2)*(n+1)+1 <= 2*n+2`, which is impossible.
5. **Infimum guard.** `graphRamsey` is an infimum over natural numbers. The module
   uses the explicit finite bound before applying `Nat.sInf_mem`; it does not
   silently treat the infimum of an empty set as a valid Ramsey property.
6. **Exact upper/lower witness criteria.** Upward closure and nonempty defining
   set make `R <= N` equivalent to the actual coloring property at N. Thus a
   C4-free graph on N vertices with `N <= degree(v)+n` at every vertex proves
   `N < R`. Conversely, failure of the coloring property supplies precisely such
   a graph. For `N=n+d`, the inequality is minimum degree at least d.

## Boundary cases

- n=0: the star is one isolated vertex. Its containment is equivalent to the
  ambient vertex set being nonempty. All star lemmas still have this meaning.
- Empty ambient type: the star is not contained, and the universal obstruction
  inequality is vacuous. No vertex is selected without an existence hypothesis.
- N=0: a graph on the empty set gives the expected lower witness `0 < R`.
- d=0: on n vertices a star with n leaves cannot embed, and the minimum-degree
  obstruction is automatic. The witness lemma correctly yields `n < R` when
  the chosen graph is C4-free.

## Verification status at this checkpoint

No successful Lean compiler result has yet been obtained. Cold imports stalled
before diagnostics; even a separate no-Mathlib baseline timed out. The stale
Bridge compiler was terminated with exit 130 at the parent agent's request to
reduce resource contention. The full current module must be compiled after the
W18Counting dependency is available. There are no `sorry`, `admit`, or custom
axiom declarations in the candidate text. Textual absence is not presented as a
kernel-check receipt.

The intended dependency direction is `W18Counting -> W18Bridge`. W18Extension
also imports W18Counting and does not need W18Bridge, so there is no cycle.
