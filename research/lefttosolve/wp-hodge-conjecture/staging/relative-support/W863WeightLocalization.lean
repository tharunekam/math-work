import Mathlib.Algebra.Group.Hom.Basic

/-! Abstract low-weight step for the singular-support localization route.
All geometric, exactness and weight hypotheses are explicit. Native pending. -/
namespace W863WeightLocalization

variable {A B S E X : Type*}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup S]
  [AddCommGroup E] [AddCommGroup X]

/-- Strictness to a pure ambient target supplies a low-weight preimage.
Preservation and vanishing of the low level in the obstruction group
kill its obstruction. Exactness then gives an ambient decomposition. -/
theorem ambient_split_of_weight_cut
    (f : A →+ B) (i : S →+ B) (j : B →+ X) (o : B →+ E)
    (lowB : B → Prop) (lowE : E → Prop)
    (hstrict : ∀ y, ∃ z, lowB z ∧ j z = j y)
    (hpres : ∀ z, lowB z → lowE (o z))
    (hvanish : ∀ w, lowE w → w = 0)
    (hker : ∀ z, o z = 0 → ∃ x s, z = f x + i s) :
    ∀ y, ∃ x s, j y = j (f x) + j (i s) := by
  intro y
  obtain ⟨z, hz, hj⟩ := hstrict y
  obtain ⟨x, s, hxs⟩ := hker z (hvanish (o z) (hpres z hz))
  refine ⟨x, s, ?_⟩
  calc
    j y = j z := hj.symm
    _ = j (f x + i s) := congrArg j hxs
    _ = j (f x) + j (i s) := map_add j _ _

end W863WeightLocalization
