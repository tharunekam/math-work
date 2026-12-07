import Mathlib

namespace FleetHelpers.CoupledSingletons

/-- Each of the four possible faces of a square yields one of two pair bounds. -/
theorem face_alternative (s v p q mt mu ht hu g : ℝ)
    (faces : 8*s*v ≤ mt ∨ 8*s*v ≤ mu ∨
      (8*s ≤ g ∧ 8*p*q ≤ 6*ht) ∨ (8*v ≤ g ∧ 8*p*q ≤ 6*hu)) :
    8*s*v ≤ max mt mu ∨
      (8*min s v ≤ g ∧ 8*p*q ≤ 6*max ht hu) := by
  rcases faces with h | h | ⟨h, k⟩ | ⟨h, k⟩
  · exact Or.inl (h.trans (le_max_left _ _))
  · exact Or.inl (h.trans (le_max_right _ _))
  · right
    constructor
    · exact (mul_le_mul_of_nonneg_left (min_le_left s v) (by norm_num : (0:ℝ) ≤ 8)).trans h
    · exact k.trans (mul_le_mul_of_nonneg_left (le_max_left ht hu) (by norm_num : (0:ℝ) ≤ 6))
  · right
    constructor
    · exact (mul_le_mul_of_nonneg_left (min_le_right s v) (by norm_num : (0:ℝ) ≤ 8)).trans h
    · exact k.trans (mul_le_mul_of_nonneg_left (le_max_right ht hu) (by norm_num : (0:ℝ) ≤ 6))

/-- Restrict one singleton to an interval and bound any smaller companion. -/
theorem interval_upper (l s v m g : ℝ) (hl : 0 < l) (hls : l ≤ s)
    (hv : 0 ≤ v) (hvs : v ≤ s) (h : 8*s*v ≤ m ∨ 8*min s v ≤ g) :
    v ≤ max (m / (8*l)) (g/8) := by
  rcases h with h | h
  · apply le_trans _ (le_max_left _ _)
    apply (le_div_iff₀ (by positivity : 0 < 8*l)).2
    calc
      v * (8*l) ≤ v * (8*s) := mul_le_mul_of_nonneg_left (by linarith) hv
      _ = 8*s*v := by ring
      _ ≤ m := h
  · apply le_trans _ (le_max_right _ _)
    rw [min_eq_right hvs] at h
    linarith

/-- Express twice an atom's weight through its positive signature size. -/
theorem signature_spend (d : ℕ) (a : ℝ) (hd : 1 ≤ d) :
    2*a = (d:ℝ)*a + (if d=1 then a else 0) - ((d-2:ℕ):ℝ)*a := by
  by_cases h : d=1
  · subst d
    norm_num <;> ring
  · have h2 : 2 ≤ d := by omega
    rw [if_neg h, Nat.cast_sub h2]
    norm_num <;> ring

/-- Sum the signature-spend identity for a finite family of atoms. -/
theorem total_spend {ι : Type*} (t : Finset ι) (d : ι → ℕ) (a : ι → ℝ)
    (hd : ∀ i ∈ t, 1 ≤ d i) :
    2 * (∑ i ∈ t, a i) =
      (∑ i ∈ t, (d i:ℝ)*a i) + (∑ i ∈ t, if d i=1 then a i else 0) -
      (∑ i ∈ t, ((d i-2:ℕ):ℝ)*a i) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  exact signature_spend (d i) (a i) (hd i hi)

end FleetHelpers.CoupledSingletons
