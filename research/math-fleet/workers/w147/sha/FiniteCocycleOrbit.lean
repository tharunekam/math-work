import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite

namespace BSDResearch

/-- The finite-orbit argument is described in @carterleffen's BSD/ShaTorsion notes,
included in the accepted number-field weakBSD source credited to @tugayabdulla.
Here the statement applies to any additive coefficient group and uses the
number of distinct cocycle values as an explicit multiplier.
A cocycle with finite image is annihilated, modulo coboundaries, by the
cardinality of that image. Translation by a group element permutes its values. -/
theorem finiteRange_annihilator
    {G A : Type*} [Group G] [AddCommGroup A]
    (action : G → A →+ A) (c : G → A)
    (cocycle : ∀ g h, c (g * h) = c g + action g (c h))
    (finiteRange : (Set.range c).Finite) :
    0 < Nat.card (Set.range c) ∧
      ∃ P : A, ∀ g, Nat.card (Set.range c) • c g = action g P - P := by
  classical
  let S := Set.range c
  letI : Fintype S := finiteRange.fintype
  letI : Nonempty S := ⟨⟨c 1, ⟨1, rfl⟩⟩⟩
  let Q : A := ∑ x : S, x.val
  refine ⟨Nat.card_pos, -Q, ?_⟩
  intro g
  let translate : S → S := fun x =>
    ⟨c g + action g x.val, by
      rcases x.property with ⟨h, hh⟩
      exact ⟨g * h, by rw [cocycle, hh]⟩⟩
  have onto : Function.Surjective translate := by
    rintro ⟨y, h, rfl⟩
    refine ⟨⟨c (g⁻¹ * h), ⟨g⁻¹ * h, rfl⟩⟩, Subtype.ext ?_⟩
    change c g + action g (c (g⁻¹ * h)) = c h
    rw [← cocycle, mul_inv_cancel_left]
  let perm : S ≃ S := Equiv.ofBijective translate
    ⟨(Finite.injective_iff_surjective).2 onto, onto⟩
  have hsum : (∑ x : S, (c g + action g x.val)) = Q := by
    exact perm.sum_comp (fun x : S => x.val)
  have h : Fintype.card S • c g + action g Q = Q := by
    simpa [Finset.sum_add_distrib, Q, map_sum] using hsum
  rw [Nat.card_eq_fintype_card]
  calc
    Fintype.card S • c g = Q - action g Q := eq_sub_of_add_eq h
    _ = action g (-Q) - (-Q) := by rw [map_neg, sub_neg_eq_add, add_comm, sub_eq_add_neg]

end BSDResearch

#print axioms BSDResearch.finiteRange_annihilator
