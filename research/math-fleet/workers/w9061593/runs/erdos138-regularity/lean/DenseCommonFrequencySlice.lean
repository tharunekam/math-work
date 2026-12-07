import CommonAffineFrequencyLines

namespace E138Regularity.Higher
open Finset OMA.AP4Counting
open scoped BigOperators
open Classical

/-- Two distinct sections of a dense finite relation share a dense set of
actual coordinate values. The numerical margin pays for coincident sections. -/
theorem two_distinct_sections_overlap {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (A : Y → Finset X) {β : ℝ} (β0 : 0 ≤ β)
    (mass : β ≤ 𝔼 a : Y, 𝔼 x : X, if x ∈ A a then (1:ℝ) else 0)
    (margin : 4 ≤ β^2*(Fintype.card Y:ℝ)) :
    ∃ a b : Y, a≠b ∧ β^2/2 ≤ 𝔼 x : X, if x∈A a ∩ A b then (1:ℝ) else 0 := by
  classical
  let W (a : Y) (x : X) : ℝ := if x∈A a then 1 else 0
  let col (x : X) := 𝔼 a : Y, W a x
  let pair (a b : Y) := 𝔼 x : X, W a x*W b x
  have point (a b : Y) (x : X) :
      W a x*W b x=(if x∈A a ∩ A b then (1:ℝ) else 0) := by
    by_cases ha : x∈A a <;> by_cases hb : x∈A b <;> simp [W,ha,hb]
  have cap (a b : Y) : pair a b ≤ 1 := by
    have raw := Finset.expect_le_expect (s:=univ) (fun (x : X) _ =>
      show W a x*W b x ≤ 1 by rw [point]; split <;> norm_num)
    simpa only [Fintype.expect_const] using raw
  have α : β ≤ 𝔼 x : X, col x := by
    change β ≤ 𝔼 x : X, 𝔼 a : Y, W a x
    rw [expect_comm]
    exact mass
  have reorder : (𝔼 x : X, (col x)^2)=𝔼 a : Y, 𝔼 b : Y, pair a b := by
    simp only [col,pair,pow_two,Fintype.expect_mul_expect]
    rw [expect_comm]
    apply congrArg (fun F : Y → ℝ => 𝔼 a : Y, F a)
    funext a
    exact expect_comm _ _ _
  have energy := (pow_le_pow_left₀ β0 α 2).trans (real_expect_square col)
  rw [reorder] at energy
  by_contra h
  push_neg at h
  have bar (a b : Y) : pair a b ≤ β^2/2+(if a=b then (1:ℝ) else 0) := by
    by_cases eq : a=b
    · rw [if_pos eq]
      exact (cap a b).trans (le_add_of_nonneg_left (by positivity))
    · rw [if_neg eq,add_zero]
      have hb := (h a b eq).le
      simpa only [pair,point] using hb
  have diag (a : Y) : (𝔼 b : Y, if a=b then (1:ℝ) else 0)=1/(Fintype.card Y:ℝ) := by
    simp [Fintype.expect_eq_sum_div_card]
  have bound (a : Y) : (𝔼 b : Y, pair a b) ≤ β^2/2+1/(Fintype.card Y:ℝ) := by
    have hbar := Finset.expect_le_expect (s:=univ) (fun b _ => bar a b)
    simpa only [expect_add_distrib,Fintype.expect_const,diag] using hbar
  have upper := Finset.expect_le_expect (s:=univ) (fun a _ => bound a)
  rw [Fintype.expect_const] at upper
  have y0 : 0 < (Fintype.card Y:ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Y)
  have tiny : 1/(Fintype.card Y:ℝ) < β^2/2 := (div_lt_iff₀ y0).mpr (by linarith only [margin])
  linarith only [energy,upper,tiny]

end E138Regularity.Higher
