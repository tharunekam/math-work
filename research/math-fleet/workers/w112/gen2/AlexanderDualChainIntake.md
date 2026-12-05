# Alexander-dual incidence and relative chain intake

The held MO-364725 root uses combinatorial Alexander duality to pass between acyclic completions and integral spanning trees. The mathematical application is in `f26f40bb8a82726c332fed4e121847795ebb98c2:research/math-fleet/workers/w112/gen2/AllDegreesSpanningTrees.md`. The new support is confined to the signed complement comparison in the canonical finite-simplex chain model.

Fix a finite, linearly ordered ground set V with m vertices. A simplex S with p+1 vertices complements to V minus S with m−p−1 vertices, giving cochain degree m−p−2. The relative chains of the ambient simplex modulo K have surviving simplex basis exactly at S outside K. Their complements are the faces of the combinatorial dual.

The worker should formalize the actual orientation/sign map on ordered finite subsets, including the single-deletion incidence identity. With the sign of the concatenation of sorted S and its sorted complement, complementing a boundary and taking the coboundary of the complement differ by the degree sign (−1)^p. A consistent degree-dependent normalization is acceptable. The required second declaration is a well-defined relative-chain-to-dual-cochain comparison in a fixed degree, respecting the quotient rather than only proving a scalar sign identity. The exact augmented/empty-face conventions and proved endpoint degrees must appear in the declarations or their checked scope.

Use the upstream-pinned Lean project and zero holes. Preserve the exact command, source commit, imports, strict forbidden-placeholder check, axiom audit and successful outputs for the resumed worker. A complete all-degree Alexander duality package or root submission is outside this independently scoped support deliverable.
