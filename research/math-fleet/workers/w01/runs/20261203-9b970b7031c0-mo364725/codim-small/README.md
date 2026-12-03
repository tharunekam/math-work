# Complete small-codimension family

The exact theorem `W01MO364725.CodimSmall.small_codimension_extension` proves the original integral-acyclic extension conclusion for every positive dimension n on m vertices whenever m≤n+3. It requires neither a density bound nor an extra lower-skeleton premise; the original singleton hypothesis is unnecessary for this stronger special case.

Exact dimension forces m≥n+1. For m=n+1, the full face is already present. For m=n+2, a signed top boundary forces an absent facet; the cone dual to its opposite vertex contains the original complex and gives the extension. For m=n+3, the signed cut theorem permits successive free face-coface collapses of an initial cone while preserving every input face and every required ridge. The final complex has precisely the required dimension and remains integrally acyclic.

The strict separate-module build exited0; all audited results use only propext, Classical.choice and Quot.sound. Exact source SHA256:3ecdb87ac0aad8a5e481346ce9c378bba33db62dd42a709e1ba78ee7d7d87c8e. The immutable manifest, raw log, receipt, runner and source review are preserved. This is local Lean verification, not a new hosted submission or solution of the unrestricted original.

Combined with the completed n≤2 cases and the verified3(m−n)−1 density theorem, any counterexample must satisfy n≥3,m≥n+4 and have at least3(m−n) missing n-element faces. No such counterexample has been established.
