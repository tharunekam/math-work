# MO-361229 — exact theorem and proof plan

The target is the registered implication for all finite-type integer algebras: an abstract ring isomorphism of the profinite completions and the hypothesis that the first ring is a domain imply that the second ring is a domain. The statement module is `OMAStatements.S_mo_361229`. Its registered theorem is an obligation, never a lemma used by our proofs.

The predecessor already proved that an abstract completion isomorphism gives a bijection of closed points preserving their completed local rings and residue fields. Twelve Lean modules have predecessor exit-zero receipts; none certifies the registered conclusion. The mathematical manuscript applies the dimension formula at closed points, Serre's pole-order theorem for arithmetic zeta functions and analytic reducedness in excellent local domains. Those theorems require real Lean proofs or sound replacements.

1. Recheck the seven reconstruction modules over the actual upstream statement. A single-file probe removes the two duplicate local definitions byte-for-byte and obtains them exclusively from the canonical import.
2. Reindex a completed-ring isomorphism's local residue-field norms. This gives equality of the complex closed-point Euler products, with no unproved convergence, meromorphic continuation or pole-count assumption built into the identity.
3. Prove the full special case when the first ring alone is finite. An injective diagonal into the completion for the other ring is the new ingredient.
4. Prove reducedness transfer (including mixed characteristic), and isolate the geometric statement which places every irreducible component in the same dimension. Explore an arithmetic route recognizing the number of components. The Euler-product identity alone does not prove a pole-order formula.
5. Assemble the exact registered theorem, check its nonce-bound axiom report with the unchanged upstream checker, and publish only after those checks pass.

The new source files start as candidates. Only their own receipts establish kernel acceptance.
