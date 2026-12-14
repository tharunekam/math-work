import Mathlib

namespace W32StripMasks

theorem strip_zero_same_orientation {F : Type*} [Field F]
    (S T : Set F) {u v u' v' : F}
    (ha : (u ∈ S ∧ v ∉ T) ∨ (u ∉ S ∧ v ∈ T))
    (hb : (u' ∈ S ∧ v' ∉ T) ∨ (u' ∉ S ∧ v' ∈ T))
    (h : (u-u') * (v-v') = 0) :
    ((u ∈ S ∧ u' ∈ S) ∨ (u ∉ S ∧ u' ∉ S)) ∧
      (u = u' ∨ v = v') := by
  have he : u = u' ∨ v = v' := by
    rcases mul_eq_zero.mp h with h₁ | h₂
    · exact Or.inl (sub_eq_zero.mp h₁)
    · exact Or.inr (sub_eq_zero.mp h₂)
  refine ⟨?_, he⟩
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact Or.inl ⟨ha.1, hb.1⟩
  · rcases he with h₁ | h₂
    · subst u'
      exact (hb.1 ha.1).elim
    · subst v'
      exact (ha.2 hb.2).elim
  · rcases he with h₁ | h₂
    · subst u'
      exact (ha.1 hb.1).elim
    · subst v'
      exact (hb.2 ha.2).elim
  · exact Or.inr ⟨ha.1, hb.1⟩

theorem nonzero_pin_snd_unique {F : Type*} [Field F]
    {u v x y₁ y₂ L : F} (hL : L ≠ 0)
    (h₁ : (u-x)*(v-y₁) = L) (h₂ : (u-x)*(v-y₂) = L) :
    y₁ = y₂ := by
  have hne : u-x ≠ 0 := by
    intro hx
    apply hL
    calc
      L = (u-x)*(v-y₁) := h₁.symm
      _ = 0 := by rw [hx, zero_mul]
  have hz : (u-x)*((v-y₁)-(v-y₂)) = 0 := by
    rw [mul_sub, h₁, h₂, sub_self]
  rcases mul_eq_zero.mp hz with hz | hz
  · exact (hne hz).elim
  · calc
      y₁ = v-(v-y₁) := by ring
      _ = v-(v-y₂) := by rw [sub_eq_zero.mp hz]
      _ = y₂ := by ring

theorem nonzero_pin_fst_injective {F : Type*} [Field F]
    {u v L : F} (hL : L ≠ 0) :
    Function.Injective
      (fun z : {z : F × F // (u-z.1)*(v-z.2) = L} => z.val.1) := by
  intro a b hab
  apply Subtype.ext
  have h₂ : (u-a.val.1)*(v-b.val.2) = L := by
    simpa only [hab] using b.property
  exact Prod.ext hab (nonzero_pin_snd_unique hL a.property h₂)

theorem nonzero_pin_snd_injective {F : Type*} [Field F]
    {u v L : F} (hL : L ≠ 0) :
    Function.Injective
      (fun z : {z : F × F // (u-z.1)*(v-z.2) = L} => z.val.2) := by
  intro a b hab
  apply Subtype.ext
  have h₁ : (v-a.val.2)*(u-a.val.1) = L := by
    rw [mul_comm]
    exact a.property
  have h₂ : (v-a.val.2)*(u-b.val.1) = L := by
    rw [hab, mul_comm]
    exact b.property
  exact Prod.ext (nonzero_pin_snd_unique hL h₁ h₂) hab

theorem strip_overlap_algebra (p q a c : ℤ) :
    a*(p-2*q+c)+c*(p-2*q+a)+2*(q-a)*(q-c) =
      2*q^2+(p-4*q)*(a+c)+4*a*c := by
  ring

theorem strip_degree (p q : ℕ) (hq : q ≤ p) :
    (p-q)+q-1 = p-1 := by
  omega

theorem strip_row_weight (p q t : ℤ) :
    (p-1)*t+(2*q*(p-q)-(p-1)) =
      2*q*(p-q)+(t-1)*(p-1) := by
  ring

theorem exclusive_probability_lower {a c : ℝ}
    (ha : a ≤ 1/2) (hc : 0 ≤ c) :
    a ≤ a*(1-c)+(1-a)*c := by
  have h : 0 ≤ c*(1-2*a) := mul_nonneg hc (by linarith)
  nlinarith

end W32StripMasks
