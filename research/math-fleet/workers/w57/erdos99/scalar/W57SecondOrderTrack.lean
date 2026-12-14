import Mathlib

namespace W57.SecondOrderTrack

theorem gap_identity (a b x e : ℝ) :
    x^2 - (a+b)*x + a*b + 2*e = (x-a)*(x-b) + 2*e := by
  ring

theorem gap_unit_positive (a b x e : ℝ) (hab : a ≤ b)
    (hx : x ≤ a ∨ b ≤ x) (he : 0 < e) :
    0 < x^2 - (a+b)*x + a*b + 2*e := by
  rw [gap_identity]
  have h : 0 ≤ (x-a)*(x-b) := by
    rcases hx with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
        (sub_nonpos.mpr (h.trans hab))
    · exact mul_nonneg (sub_nonneg.mpr (hab.trans h)) (sub_nonneg.mpr h)
  linarith

theorem gap_diameter_negative (a b x e : ℝ)
    (h : 2*e < (x-a)*(b-x)) :
    x^2 - (a+b)*x + a*b + 2*e < 0 := by
  calc
    x^2 - (a+b)*x + a*b + 2*e = 2*e - (x-a)*(b-x) := by ring
    _ < 0 := sub_neg.mpr h

theorem neutral_chord_identity (D g c s : ℝ) (h : c^2+s^2=1) :
    (D*(g*c+1-g))^2 + (D*g*s)^2 =
      D^2*(1-2*g*(1-g)*(1-c)) := by
  calc
    _ = D^2*(1-2*g*(1-g)*(1-c)) + D^2*g^2*(c^2+s^2-1) := by ring
    _ = _ := by rw [h]; ring

theorem neutral_chord_shrinks (D g c : ℝ) (hD : 0 < D)
    (hg : 0 < g) (hg' : g < 1) (hc : c < 1) :
    D^2*(1-2*g*(1-g)*(1-c)) < D^2 := by
  have h : 0 < 2*g*(1-g)*(1-c) :=
    mul_pos (mul_pos (mul_pos (by norm_num) hg) (sub_pos.mpr hg'))
      (sub_pos.mpr hc)
  have hD' : 0 < D^2 := pow_pos hD 2
  calc
    _ < D^2*1 := mul_lt_mul_of_pos_left (by linarith) hD'
    _ = _ := mul_one _

theorem neutral_chord_endpoints (D g c : ℝ) (hg : g=0 ∨ g=1) :
    D^2*(1-2*g*(1-g)*(1-c)) = D^2 := by
  rcases hg with rfl | rfl <;> ring

open scoped BigOperators

theorem endpoint_stress_support {ι : Type*} [Fintype ι] (w g : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (h : ∑ i, w i * g i ≤ ∑ i, w i * (g i)^2)
    (i : ι) (hwi : 0 < w i) : g i = 0 ∨ g i = 1 := by
  classical
  have hnon : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ w j * (g j * (1-g j)) :=
    fun j _ => mul_nonneg (hw j) (mul_nonneg (hg j).1 (sub_nonneg.mpr (hg j).2))
  have hsum : ∑ j, w j * (g j * (1-g j)) ≤ 0 := by
    calc
      _ = (∑ j, w j * g j) - (∑ j, w j * (g j)^2) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ ≤ 0 := sub_nonpos.mpr h
  by_cases h0 : g i = 0
  · exact Or.inl h0
  by_cases h1 : g i = 1
  · exact Or.inr h1
  have hp : 0 < w i * (g i * (1-g i)) :=
    mul_pos hwi (mul_pos (lt_of_le_of_ne (hg i).1 (Ne.symm h0))
      (sub_pos.mpr (lt_of_le_of_ne (hg i).2 h1)))
  have hle := Finset.single_le_sum hnon (Finset.mem_univ i)
  linarith

end W57.SecondOrderTrack
