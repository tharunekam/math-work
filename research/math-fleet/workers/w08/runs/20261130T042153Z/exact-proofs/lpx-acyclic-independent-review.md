# Independent review: acyclic Laborde–Payan–Xuong reduction

**Result: pass for ordinary mathematics and static Lean source review. Actual pinned compilation and axiom validation remain pending.**

Reviewed exact target `opg-stable-set-meeting-all-longest-directed-paths.R2.H1`, proof SHA256 `a07a04595ad7d90baffa7452efcdd4e9b4d965e63b66cae4f2d2d12d8b822ff5` (1542 bytes, 39 lines). The exact reduction and statement definitions were independently read at main `db230c690cf156e619ea19c172a35d978480b80e`; their blob and SHA256 identities are recorded in the JSON report and match the earlier research pins.

The proof chooses the fixed set of source vertices. It is stable immediately. If a longest path had an incoming edge into its first vertex, `Fin.induction` produces a positive transitive path from that predecessor to every vertex on the path. Acyclicity excludes the predecessor from the path's range. Prepending it with `Fin.cons` therefore yields an injective directed path with one more arc, contradicting maximality. The successor indices match the documented induction and tuple APIs. The cases of zero vertices and a path with zero arcs require no extra assumptions.

The candidate states the exact H1 type and preserves every quantifier. It uses no `sorry`, new axiom, unsafe evaluation, or custom elaboration. The imported original problem statement contains `sorry`, but neither that theorem nor the reduction's `main` theorem is invoked. The dependency distinction must still be confirmed by the actual compiled axiom report.

This records an existing known acyclic case in an unclosed catalog leaf. Alternate R1 already contains related private mathematics. No novelty or resolution of the remaining cyclic case is claimed.

The author's unmodified repository lint reports success at the pinned main revision; this review read that evidence and independently checked the source identities. It did not run Lean or fabricate an axiom set. There are no blocking source-review findings.

## Primary API references

- https://leanprover-community.github.io/mathlib4_docs/Init/Data/Fin/Lemmas.html
- https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Fin/Tuple/Basic.html
- https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#Relation.TransGen

These current official documentation pages corroborate API shapes; the actual repository runtime remains the decisive version-specific check.
