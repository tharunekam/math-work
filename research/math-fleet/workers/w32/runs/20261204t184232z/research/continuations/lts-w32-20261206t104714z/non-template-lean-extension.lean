import Mathlib

namespace Fleet661

/-- A binary tuple not equal to the complement of the other tuple agrees somewhere. -/
theorem binary_tag_cross_agree {ι : Type*} (a b : ι → Bool)
    (h : a ≠ fun i => !(b i)) : ∃ i, a i = b i := by
  classical
  by_contra hn
  apply h
  funext i
  have hne : a i ≠ b i := by
    intro he
    exact hn ⟨i, he⟩
  cases ha : a i <;> cases hb : b i <;> simp_all

/-- Two edges with distinct forced values in the same slot rule out a common template. -/
theorem forced_slot_no_common_template {ι α : Type*}
    (s : ι) (a b c d : ι → α)
    (hne : a s ≠ c s)
    (h₁ : ∀ i, a i = b i → i = s)
    (h₂ : ∀ i, c i = d i → i = s) :
    ¬ ∃ t : ι → α,
      (∃ i, a i = t i ∧ b i = t i) ∧
      (∃ j, c j = t j ∧ d j = t j) := by
  rintro ⟨t, ⟨i, ha, hb⟩, ⟨j, hc, hd⟩⟩
  have hi := h₁ i (ha.trans hb.symm)
  have hj := h₂ j (hc.trans hd.symm)
  subst i
  subst j
  exact hne (ha.trans hc.symm)

end Fleet661
