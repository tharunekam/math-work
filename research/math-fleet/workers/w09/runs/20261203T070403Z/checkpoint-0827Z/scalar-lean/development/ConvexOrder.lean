import ChooseBridge
import Mathlib.Analysis.Convex.Function

namespace MO121687.Scalar
open Finset

private def step (f : ℕ → ℝ) (j : ℕ) : ℝ := f (j+1)-f j

private theorem piecewise_expansion (f : ℕ → ℝ) (D a : ℕ) (ha : a ≤ D) :
    f a = (f 0 + step f 0*(a:ℝ)) +
      ∑ j ∈ range D, (step f (j+1)-step f j)*((a-(j+1):ℕ):ℝ) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h (j : ℕ) :
        (((a+1)-(j+1):ℕ):ℝ) = ((a-(j+1):ℕ):ℝ)+(if j<a then 1 else 0) := by
      split <;> exact_mod_cast (by omega : a+1-(j+1) = a-(j+1)+_)
    simp_rw [h,mul_add,mul_ite,mul_one,mul_zero]
    rw [sum_add_distrib]
    have hcut :
        (∑ j ∈ range D, if j<a then step f (j+1)-step f j else 0) = step f a - step f 0 := by
      rw [← sum_filter,← sum_range_sub (step f) a]
      congr 1
      ext j
      simp only [mem_filter,mem_range]
      omega
    rw [hcut,Nat.cast_add_one]
    have ih' := ih (by omega)
    have hd : f (a+1) = f a + step f a := by dsimp [step]; ring
    linarith

/-- Discrete convexity on the finite support suffices. The test function can
have arbitrary values past the maximum atom. -/
theorem discrete_convex_gap {m : ℕ} (hm : 3 ≤ m) (f : ℕ → ℝ)
    (hf : ∀ j, j+2 ≤ (m+1)*(2*m) → f (j+1)-f j ≤ f (j+2)-f (j+1)) :
    0 ≤ gap m f := by
  let D := (m+1)*(2*m)
  have hg : gap m f = gap m (fun a => (f 0+step f 0*(a:ℝ))+
      ∑ j ∈ range D, (step f (j+1)-step f j)*((a-(j+1):ℕ):ℝ)) :=
    gap_congr (fun a ha => piecewise_expansion f D a ha) (by omega)
  rw [hg,gap_add,gap_add,gap_const,gap_mul,gap_id,gap_sum, mul_zero,zero_add,zero_add]
  apply sum_nonneg
  intro j hj
  rw [gap_mul]
  by_cases h : j+2 ≤ D
  · rw [gap_call]
    exact mul_nonneg (sub_nonneg.mpr (hf j h)) (sub_nonneg.mpr (scalar_stop_loss hm _))
  · have hz : gap m (fun a => ((a-(j+1):ℕ):ℝ)) = gap m (fun _ => 0) := by
      apply gap_congr (hm := by omega)
      intro a ha
      have ha' : a ≤ D := ha
      rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]
    rw [hz, gap_const, mul_zero]

/-- The unrestricted-parameter convex order for the two scalar binomial laws. -/
theorem scalar_convex_order {m : ℕ} (hm : 3 ≤ m) (φ : ℝ → ℝ)
    (hφ : ConvexOn ℝ Set.univ φ) :
    0 ≤ gap m (fun a => φ (a:ℝ)) := by
  apply discrete_convex_gap hm
  intro j _
  obtain ⟨_,hconv⟩ := hφ
  have h := hconv (x := (j:ℝ)) (Set.mem_univ _) (y := (j:ℝ)+2) (Set.mem_univ _)
    (a := (1:ℝ)/2) (b := (1:ℝ)/2) (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show (1:ℝ)/2*(j:ℝ)+1/2*((j:ℝ)+2) = (j:ℝ)+1 by ring] at h
  push_cast
  linarith

#print axioms discrete_convex_gap
#print axioms scalar_convex_order
end MO121687.Scalar
