import CubicTruncationScale
import CubicAveraging

namespace E138Regularity.Cubic

open Finset

/-- The long-piece estimate and the total number of short pieces control a
whole translate, retaining its signed first moment. -/
theorem aggregate_row {ι : Type*} (S : Finset ι) (w : ι → ℕ) (Z : ι → ℂ) (D : ι → ℝ)
    {L W η θ : ℝ} (hL : 1 ≤ L) (hW : W ≤ L^(1/2:ℝ)) (hη : 0 ≤ η) (hθ : 0 ≤ θ)
    (reserve : 48 ≤ η*L^(1/4:ℝ)) (pay : 64*θ ≤ η)
    (count : (S.card:ℝ) ≤ 6*W+6) (mass : (∑ i ∈ S, (w i:ℝ)) ≤ L)
    (short : ∀ i ∈ S, ‖Z i‖+D i ≤ 2*(w i:ℝ))
    (long : ∀ i ∈ S, L^(1/4:ℝ) ≤ (w i:ℝ) → ‖Z i‖+D i ≤ (8*θ+η/8)*(w i:ℝ)) :
    ‖∑ i ∈ S, Z i‖ + ∑ i ∈ S, D i ≤ 3*η*L/4 := by
  let cut := L^(1/4:ℝ)
  have nonneg : 0 ≤ cut := Real.rpow_nonneg (zero_le_one.trans hL) _
  have each (i : ι) (hi : i ∈ S) :
      ‖Z i‖+D i ≤ (8*θ+η/8)*(w i:ℝ)+2*cut := by
    by_cases h : cut ≤ (w i:ℝ)
    · exact (long i hi h).trans (by linarith)
    · have h' : (w i:ℝ) ≤ cut := le_of_lt (lt_of_not_ge h)
      have hpos : 0 ≤ (8*θ+η/8)*(w i:ℝ) := by positivity
      linarith [short i hi]
  have total := total_small_cost hL hW reserve
  have waste : (S.card:ℝ)*cut ≤ η*L/4 :=
    (mul_le_mul_of_nonneg_right count nonneg).trans total
  have cost : (8*θ+η/8)*(∑ i ∈ S, (w i:ℝ)) ≤ η*L/4 := calc
    _ ≤ (8*θ+η/8)*L := mul_le_mul_of_nonneg_left mass (by positivity)
    _ ≤ (η/4)*L := mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans hL)
    _ = _ := by ring
  calc
    _ ≤ (∑ i ∈ S, ‖Z i‖)+∑ i ∈ S, D i := add_le_add (norm_sum_le _ _) le_rfl
    _ = ∑ i ∈ S, (‖Z i‖+D i) := sum_add_distrib.symm
    _ ≤ ∑ i ∈ S, ((8*θ+η/8)*(w i:ℝ)+2*cut) := sum_le_sum each
    _ = (8*θ+η/8)*(∑ i ∈ S, (w i:ℝ))+(S.card:ℝ)*(2*cut) := by
      rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
    _ ≤ _ := by linarith

/-- A lower bound on the translate-averaged correlation is incompatible
with the row estimates because the balanced signed moments cancel. -/
theorem contradiction_of_rows {G : Type*} [AddGroup G] [Fintype G] [Nonempty G]
    (f : G → ℝ) (L : ℕ) (q : ℕ → G) (Z : G → ℂ)
    {η : ℝ} (hη : 0 < η) (hL : 0 < L) (balanced : ∑ a, f a = 0)
    (large : (Fintype.card G:ℝ)*(L:ℝ)*η ≤ ∑ a, ‖Z a‖)
    (rows : ∀ a, ‖Z a‖+∑ j ∈ range L, f (a+q j) ≤ 3*η*(L:ℝ)/4) : False := by
  have cancel := translated_mass f L q
  rw [balanced,mul_zero] at cancel
  have all := sum_le_sum (s:=univ) (fun a _ => rows a)
  rw [sum_add_distrib,cancel,add_zero,sum_const,card_univ,nsmul_eq_mul] at all
  have pos : 0 < (Fintype.card G:ℝ)*(L:ℝ)*η := by positivity
  nlinarith

end E138Regularity.Cubic
