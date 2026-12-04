# Matching local factors for MO361229

Given an abstract unital ring isomorphism between products of nonzero commutative local rings, `LocalProduct.indexEquiv` constructs a bijection of their index sets. For each source index `i`, `LocalProduct.factorEquiv` identifies the two matched local rings. The theorem `LocalProduct.factorEquiv_apply` proves that the matched-coordinate map recovers the original isomorphism on every tuple. The result allows empty and infinite index sets and uses no topology.

The proof identifies each coordinate indicator with a primitive nonzero idempotent. In a local ring an idempotent or its complement is a unit, forcing the idempotent to be one or zero. Minimality for the relation `f * e = f` picks out exactly one coordinate in the product. A ring equivalence preserves this relation and therefore matches the coordinates in both directions.

This completes the factor-matching step in the existing MO361229 argument. Applying it to profinite completions still requires their product decompositions. The component-count and reducedness steps of the original problem also remain outside this module. [Existing argument](https://github.com/tharunekam/math-work/blob/research/math-fleet/w02/research/math-fleet/workers/w02/runs/20261202T033120Z-mo361229/proof.md)

The pinned Lean 4.33.1 compiler accepted the module. A second invocation printed the axioms of eight declarations. The kernel receipt records the source and log hashes, commands, toolchain and dependency pins. [Source](LocalProduct.lean) · [Axiom checks](CheckAxioms.lean) · [Raw output](axioms.txt) · [Kernel receipt](kernel-receipt.json)
