# Finite residue-coefficient support for the actual complete model

The five source modules implement the finite coefficient extension needed to use a principal generator over an algebraic closure of the residue field in the actual complete local model. They contain 13 audited theorem declarations and zero placeholders. Native Lean verification remains pending.

Let B be the current complete DVR, let E be its characteristic-zero fraction field, and let Ω be an algebraic closure of its finite residue field κ. A finite coefficient set generates a finite intermediate field M of Ω over κ. Its power basis has a monic minimal polynomial over κ. The residue map lifts this polynomial to a monic polynomial P over B. Irreducibility descends from the residue polynomial and transfers to E by the pinned Mathlib Gauss lemma.

The actual extension field is L = AdjoinRoot(P mapped to E). The actual coefficient order is C = integralClosure B L. The existing finite-extension theorem gives a complete DVR, its actual fraction field L and finiteness over B. The integral adjoined root gives a root of the residue minimal polynomial in the residue field of C. PowerBasis.lift then embeds M into this residue field.

The embedding extension theorem supplies a compatible embedding of that residue field into the same Ω. Composing with the residue map of C gives a local reduction map realizing each originally chosen coefficient. Compatibility with B is explicit.

The original complete base S and its fraction field F can then be retained while L is enlarged to its finite normal closure over the original ground field K. The new actual order is D = integralClosure S G. The source constructs the inclusion C into D using IsIntegralClosure.lift, proves its injectivity through the actual common field G, and extends the reduction to D while preserving every realized coefficient. The conclusion includes finite-dimensionality and the Galois property over K, plus completeness and the genuine fraction field of D.

For the registered Beal model, substitute K = Q₅, S = the normalized coefficient order, F = its fraction field, and B = integralClosure S E. The finite residue hypothesis on B follows from the existing residue-field equivalence for S and finite-dimensionality of E over F. FiveFiniteResidueField.lean supplies this integral-closure finiteness step directly.

## Source modules

- FiveFiniteResidueLift.lean supplies four theorems for monic lifting, actual residue embeddings and the finite complete order.
- FiveFiniteResidueSupport.lean supplies four theorems for the finite coefficient field, compatible closure embeddings and coefficient realization.
- FiveResidueReductionExtension.lean supplies three theorems preserving reductions and coefficients under finite integral-order enlargement.
- FiveGaloisResidueSupport.lean supplies the explicit finite normal-closure and complete-order construction over the original ground field.
- FiveFiniteResidueField.lean derives finiteness of the actual residue field.

The sources use the existing FiveFiniteExtensionComplete and FiveFiniteGaloisSupport APIs and pinned Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474. Their dependency sources were read at owner checkpoint 4e4fb0ea713d70d7918cd3e66cf25bb310aec112. All typeclass declarations inside tactic proofs use ordinary have or let, following the pinned linter.

The remaining integration supplies the finite coefficient list from the actual principal generator and horizontal point relations, combines this with the owner's generic torsion specialization theorem, and validates the whole source chain natively.
