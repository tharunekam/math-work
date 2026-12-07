import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Abel

namespace WheelGapWords

variable {ι G : Type*} [AddCommGroup G]

/-- Two marked tuples with identical offsets from a specified anchor. -/
def SameOffsets (base : ι) (allowed : ι → G → Prop) :=
  {pair : (ι → G) × (ι → G) //
    (∀ i, allowed i (pair.1 i) ∧ allowed i (pair.2 i)) ∧
    ∀ i, pair.2 i - pair.2 base = pair.1 i - pair.1 base}

/-- A common translation and the tuple of starting sites it preserves. -/
def CommonShift (allowed : ι → G → Prop) :=
  {pair : G × (ι → G) //
    ∀ i, allowed i (pair.2 i) ∧ allowed i (pair.2 i + pair.1)}

private theorem shifted_site (base : ι) (allowed : ι → G → Prop)
    (c : SameOffsets base allowed) (i : ι) :
    c.val.1 i + (c.val.2 base - c.val.1 base) = c.val.2 i := by
  calc
    c.val.1 i + (c.val.2 base - c.val.1 base) =
        (c.val.1 i - c.val.1 base) + c.val.2 base := by abel
    _ = (c.val.2 i - c.val.2 base) + c.val.2 base := by rw [c.property.2 i]
    _ = c.val.2 i := sub_add_cancel _ _

/-- The common translation is determined by the two anchor sites. -/
def offsetsEquivShift (base : ι) (allowed : ι → G → Prop) :
    SameOffsets base allowed ≃ CommonShift allowed where
  toFun c :=
    ⟨(c.val.2 base - c.val.1 base, c.val.1), fun i =>
      ⟨(c.property.1 i).1,
        (shifted_site base allowed c i).symm ▸ (c.property.1 i).2⟩⟩
  invFun s :=
    ⟨(s.val.2, fun i => s.val.2 i + s.val.1),
      fun i => s.property i, fun _ => by dsimp; abel⟩
  left_inv c := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext i
      exact shifted_site base allowed c i
  right_inv s := by
    apply Subtype.ext
    apply Prod.ext
    · change s.val.2 base + s.val.1 - s.val.2 base = s.val.1
      abel
    · rfl

private def shiftEquivChoices (allowed : ι → G → Prop) :
    CommonShift allowed ≃ (Σ d : G, ∀ i, {v : G // allowed i v ∧ allowed i (v + d)}) where
  toFun s := ⟨s.val.1, fun i => ⟨s.val.2 i, s.property i⟩⟩
  invFun u := ⟨(u.1, fun i => (u.2 i).val), fun i => (u.2 i).property⟩
  left_inv _ := rfl
  right_inv u := by
    rcases u with ⟨d, choices⟩
    rfl

/-- The exact k-tuple collision count, with independent allowed sets at each site. -/
theorem common_translation_count [Fintype ι] [Fintype G]
    (base : ι) (allowed : ι → G → Prop) :
    Nat.card (SameOffsets base allowed) =
      ∑ d : G, ∏ i : ι, Nat.card {v : G // allowed i v ∧ allowed i (v + d)} := by
  classical
  rw [Nat.card_congr ((offsetsEquivShift base allowed).trans (shiftEquivChoices allowed))]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.card_pi]

#print axioms offsetsEquivShift
#print axioms common_translation_count

end WheelGapWords
