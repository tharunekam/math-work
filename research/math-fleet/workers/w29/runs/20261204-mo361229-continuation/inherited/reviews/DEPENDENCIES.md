# MO 361229 formal dependency audit

The canonical statement quantifies over all finite-type integer algebras, including algebras over finite fields and mixed-characteristic domains. Its completion is the compatible subring over all finite-index ideals. The mathematical manuscript first decomposes this completion into completed stalks and then recovers the ordinary irreducible-component count and reducedness.

The pinned mathlib source is commit `0df444a360eaa60ab8c11dca51a86af692955474`. The following APIs are present in this checkout.

| Mathematical step | Pinned API | Scope |
| --- | --- | --- |
| Detect equality in the original ring at its closed points | `MaximalSpectrum.toPiLocalization_injective` | All commutative semirings |
| Embed a Noetherian local ring into its maximal-ideal completion | `IsHausdorff.of_isLocalRing`, `AdicCompletion.of_injective` | Includes arbitrary Noetherian local rings with zero divisors |
| Identify residue fields before and after completion | `AdicCompletion.residueField_map_bijective` | Noetherian local rings |
| Preserve injectivity of maps between finite modules after completion | `AdicCompletion.map_injective` | A Noetherian base and module-finite target |
| Flatness of the completion | `AdicCompletion.flat_of_isNoetherian` | A Noetherian base |
| Detect irreducibility of the prime spectrum | `PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical` | The nilradical must be prime |
| Dedekind zeta at 1 | `NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT`, `NumberField.dedekindZeta_residue_pos` | Rings of integers of number fields |

[Local completion](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/AdicCompletion/LocalRing.lean) · [Noetherian separatedness](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/AdicCompletion/Noetherian.lean) · [Maximal localizations](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Spectrum/Maximal/Localization.lean) · [Nilradical and irreducibility](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Spectrum/Prime/Topology.lean) · [Dedekind zeta](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/NumberField/DedekindZeta.lean)

## Analytic reducedness

The manuscript needs reducedness of the maximal-ideal completion of a finite-type domain localized at each closed point. A flat injection can have a nonreduced target. The scalar inclusion of a field into its dual numbers is even free. Thus existing flatness and separatedness results prove the descent of reducedness along an injective map and cannot supply the ascent required here. The checkout has the field-base-change predicate `IsGeometricallyReduced`. The ring-theory tree yielded no excellence, quasi-excellence, Nagata-ring, or analytic-unramifiedness API relating the local rings at issue to these completions. These findings describe the named source tree and APIs.

In characteristic $p$, a separate argument could use finite Frobenius and exactness of Noetherian adic completion. To make this work one must prove Frobenius module-finiteness, compare the adic filtration on the Frobenius-twisted module with the usual one, and identify the resulting injective map with Frobenius on the completed ring. This does not apply to the mixed-characteristic case or count irreducible components.

## Counting ordinary components

The number-field zeta theorem in this checkout concerns ideals in the ring of integers of a number field. Its index is the absolute norm of a nonzero ideal; its pole is at 1. For example, the target permits $R=\mathbb F_p[x,y]$, whose arithmetic Euler factors count closed points of a surface, whose top-dimensional pole is at 2, and which is outside the hypotheses of that theorem. A Dedekind-zeta residue does not specialize to this case. Replacing an arithmetic Euler product with finite-field point counts would still need a point-counting theorem for general geometrically integral varieties, ordinary versus geometric component descent, and a separate treatment of characteristic zero.

Equality of local dimensions and local reducedness alone do not count components. For example, adjoining a disjoint second copy of the affine line over a finite field preserves the local dimension and regularity at every closed point, but doubles the closed-point multiplicities in each residue degree and the number of irreducible components. The arithmetic step must use the actual multiplicities in the recovered residue-field data, or a different global invariant. No complete alternative proof in the pinned library emerged from these checks.

The complete registered conclusion remains open in Lean in this work packet. The local-completion and spectrum lemmas in the adjacent source isolate the part that already follows from the available algebra.
