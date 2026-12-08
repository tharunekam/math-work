import Mathlib

namespace E138Regularity.Higher
open Finset Classical
open scoped BigOperators

/-- The actual modulated mean and its translate-product coefficient. -/
noncomputable def markedPhaseMean {G : Type*} [Fintype G] (u : G→ℝ) (phase : G→ℂ) : ℂ :=
  𝔼 x, (u x:ℂ)*phase x

theorem genuine_increment_phase_mean {G : Type*} [Fintype G] [AddCommGroup G]
    (u : G→ℝ) (phase : G→ℂ) :
    (𝔼 t : G, markedPhaseMean (fun x => u x*u (x+t)) phase)=
      markedPhaseMean u phase*((𝔼 x : G, u x):ℝ) := by
  classical
  have shift (x : G) : (𝔼 t : G, (u (x+t):ℂ))=((𝔼 t : G, u t):ℝ) := by
    rw [Complex.ofReal_expect]
    exact Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
  unfold markedPhaseMean
  rw [Finset.expect_comm,Finset.expect_mul]
  apply Finset.expect_congr rfl
  intro x _
  calc
    _ = 𝔼 t : G, ((u x:ℂ)*phase x)*(u (x+t):ℂ) := by
      apply Finset.expect_congr rfl
      intro _ _
      push_cast
      ring
    _ = _ := by rw [←Finset.mul_expect,shift]

private theorem norm_complex_expect_bound {G : Type*} [Fintype G] (z : G→ℂ) :
    ‖𝔼 x, z x‖≤𝔼 x, ‖z x‖ := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)

theorem positive_marked_phase_bound {G : Type*} [Fintype G] (u : G→ℝ) (phase : G→ℂ)
    (nonneg : ∀ x, 0≤u x) (bounded : ∀ x, ‖phase x‖≤1) :
    ‖markedPhaseMean u phase‖≤𝔼 x, u x := by
  apply (norm_complex_expect_bound _).trans
  apply Finset.expect_le_expect
  intro x _
  rw [norm_mul,Complex.norm_of_nonneg (nonneg x)]
  exact (mul_le_mul_of_nonneg_left (bounded x) (nonneg x)).trans (by rw [mul_one])

/-- A genuine heavy coefficient of a nonnegative input stays heavy at
the identical frequency on a positive proportion of independent
increments. Both the new coefficient and the density use eta²/2. -/
theorem true_positive_fourier_increment {G : Type*} [Fintype G] [AddCommGroup G]
    (u : G→ℝ) (phase : G→ℂ) (nonneg : ∀ x, 0≤u x) (cap : ∀ x, u x≤1)
    (bounded : ∀ x, ‖phase x‖≤1) {η : ℝ} (good : 0≤η) (heavy : η≤‖markedPhaseMean u phase‖) :
    ∃ T : Finset G, (η^2/2)*(Fintype.card G:ℝ)≤T.card ∧
      ∀ t∈T, η^2/2≤‖markedPhaseMean (fun x => u x*u (x+t)) phase‖ := by
  classical
  let a (t : G) := markedPhaseMean (fun x => u x*u (x+t)) phase
  let T := univ.filter (fun t => η^2/2≤‖a t‖)
  have meanNonneg : 0≤𝔼 x, u x := Finset.expect_nonneg (fun x _ => nonneg x)
  have result : η^2≤𝔼 t : G, ‖a t‖ := calc
    _ = η*η := by ring
    _ ≤ ‖markedPhaseMean u phase‖*(𝔼 x : G, u x) := mul_le_mul heavy
      (heavy.trans (positive_marked_phase_bound u phase nonneg bounded)) good (norm_nonneg _)
    _ = ‖𝔼 t : G, a t‖ := by
      rw [show (𝔼 t : G, a t)=_ from genuine_increment_phase_mean u phase,norm_mul,
        Complex.norm_of_nonneg meanNonneg]
    _ ≤ _ := norm_complex_expect_bound a
  have acap (t : G) : ‖a t‖≤1 := calc
    _ ≤ 𝔼 x : G, u x*u (x+t) := positive_marked_phase_bound _ phase
      (fun x => mul_nonneg (nonneg _) (nonneg _)) bounded
    _ ≤ 𝔼 _x : G, (1:ℝ) := Finset.expect_le_expect (fun x _ =>
      (mul_le_mul (cap x) (cap (x+t)) (nonneg _) zero_le_one).trans (by rw [one_mul]))
    _ = _ := Fintype.expect_const _
  have bar (t : G) : ‖a t‖≤η^2/2+(if t∈T then 1 else 0) := by
    by_cases hit : t∈T
    · rw [if_pos hit]
      linarith only [acap t,sq_nonneg η]
    · have lt : ‖a t‖<η^2/2 := lt_of_not_ge (fun h => hit (mem_filter.mpr ⟨mem_univ _,h⟩))
      rw [if_neg hit,add_zero]
      exact lt.le
  have avg := Finset.expect_le_expect (s:=univ) (fun t _ => bar t)
  rw [Finset.expect_add_distrib,Fintype.expect_const,Fintype.expect_eq_sum_div_card
    (fun t : G => if t∈T then (1:ℝ) else 0)] at avg
  have den : η^2/2≤(T.card:ℝ)/(Fintype.card G:ℝ) := by
    simp only [Finset.sum_boole,Finset.filter_mem_eq_inter,univ_inter] at avg
    linarith only [avg,result]
  exact ⟨T,(le_div_iff₀ (by exact_mod_cast (Fintype.card_pos : 0<Fintype.card G))).mp den,
    fun t ht => (mem_filter.mp ht).2⟩

end E138Regularity.Higher
