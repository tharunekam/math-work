import Mathlib

/-!
An affine polarity-style lift of a loopless symmetric relation. The
neighbor equivalence and unique-common-neighbor result are independent
of the order of the field. Research support for Erdős 552(ii), not an
official registered statement or submission.
-/

namespace Erdos552.FieldLift

variable {V F : Type*} [Field F]

def Adj (i : V → F) (B : V → V → Prop) (u v : V × F) : Prop :=
  B u.1 v.1 ∧ u.2 + v.2 = i u.1 * i v.1

theorem adj_symm (i : V → F) (B : V → V → Prop)
    (hB : Symmetric B) : Symmetric (Adj i B) := by
  intro u v h
  exact ⟨hB h.1, by simpa [add_comm, mul_comm] using h.2⟩

theorem adj_loopless (i : V → F) (B : V → V → Prop)
    (hB : ∀ v, ¬ B v v) (u : V × F) : ¬ Adj i B u u := by
  intro h
  exact hB u.1 h.1

def neighborEquiv (i : V → F) (B : V → V → Prop) (u : V × F) :
    {v : V // B u.1 v} ≃ {v : V × F // Adj i B u v} where
  toFun v := ⟨(v.1, i u.1 * i v.1 - u.2), ⟨v.2, by ring⟩⟩
  invFun v := ⟨v.1.1, v.2.1⟩
  left_inv := by
    intro v
    rfl
  right_inv := by
    intro v
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change i u.1 * i v.val.1 - u.2 = v.val.2
      have h : u.2 + v.val.2 = i u.1 * i v.val.1 := v.property.2
      linear_combination -h

theorem common_neighbor_unique (i : V → F) (hi : Function.Injective i)
    (B : V → V → Prop) {x y z w : V × F} (hxy : x ≠ y)
    (hxz : Adj i B x z) (hyz : Adj i B y z)
    (hxw : Adj i B x w) (hyw : Adj i B y w) : z = w := by
  have h₁ : x.2 + z.2 = i x.1 * i z.1 := hxz.2
  have h₂ : y.2 + z.2 = i y.1 * i z.1 := hyz.2
  have h₃ : x.2 + w.2 = i x.1 * i w.1 := hxw.2
  have h₄ : y.2 + w.2 = i y.1 * i w.1 := hyw.2
  have ha : i x.1 ≠ i y.1 := by
    intro h
    have hfst : x.1 = y.1 := hi h
    rw [h] at h₁
    have hsnd : x.2 = y.2 := add_right_cancel (h₁.trans h₂.symm)
    exact hxy (Prod.ext hfst hsnd)
  have hm : (i x.1 - i y.1) * (i z.1 - i w.1) = 0 := by
    linear_combination -h₁ + h₂ + h₃ - h₄
  have hz : i z.1 = i w.1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr ha))
  have hzw : z.1 = w.1 := hi hz
  rw [hz] at h₁
  have hsnd : z.2 = w.2 := add_left_cancel (h₁.trans h₃.symm)
  exact Prod.ext hzw hsnd

end Erdos552.FieldLift

#print axioms Erdos552.FieldLift.adj_symm
#print axioms Erdos552.FieldLift.adj_loopless
#print axioms Erdos552.FieldLift.neighborEquiv
#print axioms Erdos552.FieldLift.common_neighbor_unique
