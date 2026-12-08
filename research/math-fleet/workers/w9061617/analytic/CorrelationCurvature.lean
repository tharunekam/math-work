import FiniteAIteration
import MixedCurvature

namespace Fleet687.ClassicalPairs
open Set Finset

private theorem scaled_difference (hs : List ℕ) (f : ℝ → ℝ) (n : ℕ) :
    naturalDiff hs (fun k ↦ f k/(2*Real.pi)) n =
      forwardDiff (hs.map (fun h ↦ (h:ℝ))) f n / (2*Real.pi) := by
  induction hs generalizing n with
  | nil => rfl
  | cons h hs ih =>
    simp only [naturalDiff,List.map_cons,forwardDiff,ih,Nat.cast_add]
    ring

private theorem canonical_radian (x : ℝ) : É.æ (x / (2*Real.pi)) = cisPhase x := by
  unfold É.æ cisPhase
  rw [show 2*Real.pi*(x/(2*Real.pi))=x by field_simp [Real.pi_ne_zero] <;> ring]
  rw [mul_comm]

private theorem sum_cast_shifts (hs : List ℕ) :
    (hs.map (fun h ↦ (h:ℝ))).sum = (hs.sum:ℝ) := by
  induction hs with
  | nil => simp
  | cons h hs ih => simp [ih]

private theorem shift_half_products (hs : List ℕ) (pos : ∀ h ∈ hs, 0 < h) :
    let X := (hs.map (fun h ↦ (h:ℝ))).prod
    1 ≤ X ∧ Real.sqrt X = (hs.map (fun h ↦ Real.sqrt h)).prod ∧
      (Real.sqrt X)⁻¹ = (hs.map (fun h ↦ (h:ℝ)^(-(1:ℝ)/2))).prod := by
  induction hs with
  | nil => simp
  | cons h hs ih =>
    have hh : (1:ℝ) ≤ h := by exact_mod_cast pos h (by simp)
    obtain ⟨hn,root,inv⟩ := ih (fun k hk ↦ pos k (by simp [hk]))
    have power : (h:ℝ)^(-(1:ℝ)/2) = (Real.sqrt h)⁻¹ := by
      rw [show -(1:ℝ)/2=-(1/2) by ring, Real.rpow_neg (Nat.cast_nonneg h), ← Real.sqrt_eq_rpow]
    simp only [List.map_cons,List.prod_cons,Real.sqrt_mul (Nat.cast_nonneg h)]
    refine ⟨one_le_mul_of_one_le_of_one_le hh hn, by rw [root], ?_⟩
    rw [mul_inv_rev,inv,power,mul_comm]

/-- The arbitrary-order derivative bounds give the precise two product weights
needed by the averaged finite A-process, including shortened or empty intervals. -/
theorem correlationRatio_curvature (F : ℕ → ℝ → ℝ) (hs : List ℕ) {P a b : ℕ}
    (hP : 0 < P) (ha : P ≤ a) (pos : ∀ h ∈ hs, 0 < h)
    (cont : Continuous (F 0)) {μ λ₀ : ℝ} (μpos : 0 ≤ μ) (λpos : 0 < λ₀)
    (chain : ∀ k x, x ∈ Set.Icc (a:ℝ) b → HasDerivAt (F k) (F (k+1) x) x)
    (slope : ∀ x ∈ Set.Icc (a:ℝ) b, |F (1+hs.length) x| ≤ μ)
    (curvature : (∀ x ∈ Set.Icc (a:ℝ) b, λ₀ ≤ F (2+hs.length) x) ∨
      (∀ x ∈ Set.Icc (a:ℝ) b, F (2+hs.length) x ≤ -λ₀)) :
    correlationRatio (fun n ↦ F 0 n/(2*Real.pi)) P a b hs ≤
      ((17+36*μ/Real.sqrt λ₀)/P)*(hs.map (fun h ↦ Real.sqrt h)).prod +
      ((90/Real.sqrt λ₀)/P)*(hs.map (fun h ↦ (h:ℝ)^(-(1:ℝ)/2))).prod := by
  let shifts := hs.map (fun h ↦ (h:ℝ))
  let X := shifts.prod
  obtain ⟨one, roots, invs⟩ := shift_half_products hs pos
  change 1 ≤ X at one
  have Xpos : 0 < X := lt_of_lt_of_le zero_lt_one one
  have Xs : 0 < Real.sqrt X := Real.sqrt_pos.2 Xpos
  have ls : 0 < Real.sqrt λ₀ := Real.sqrt_pos.2 λpos
  have pp : 0 < (P:ℝ) := by exact_mod_cast hP
  rw [← roots,← invs]
  change _ ≤ ((17+36*μ/Real.sqrt λ₀)/P)*Real.sqrt X + ((90/Real.sqrt λ₀)/P)*(Real.sqrt X)⁻¹
  by_cases ab : a ≤ b-hs.sum
  · have keep : hs.sum ≤ b := by omega
    have totalNat : (b-hs.sum)+hs.sum=b := Nat.sub_add_cancel keep
    have right : ((b-hs.sum:ℕ):ℝ) + shifts.sum = (b:ℝ) := by
      rw [show shifts.sum = (hs.sum:ℝ) from sum_cast_shifts hs]
      exact_mod_cast totalNat
    have positiveShifts (y : ℝ) (hy : y ∈ shifts) : 0 < y := by
      obtain ⟨h,hh,rfl⟩ := List.mem_map.mp hy
      exact_mod_cast pos h hh
    have raw := mixed_correlation_curvature shifts F ab positiveShifts cont (mul_pos Xpos λpos)
      (by simpa only [right] using chain)
      (M:=X*μ) (by
        rw [right]
        intro x hx
        rw [abs_mul,abs_of_nonneg Xpos.le]
        exact mul_le_mul_of_nonneg_left (by simpa [shifts] using slope x hx) Xpos.le)
      (by
        rw [right]
        rcases curvature with low | high
        · left
          intro x hx
          exact mul_le_mul_of_nonneg_left (by simpa [shifts] using low x hx) Xpos.le
        · right
          intro x hx
          rw [← mul_neg]
          exact mul_le_mul_of_nonneg_left (by simpa [shifts] using high x hx) Xpos.le)
    unfold correlationRatio
    simp_rw [scaled_difference,canonical_radian]
    apply (div_le_iff₀ pp).2
    refine raw.trans ?_
    change 17+18*(2*(X*μ)+5)/Real.sqrt (X*λ₀) ≤ _
    rw [Real.sqrt_mul Xpos.le]
    have sqrtOne : 1 ≤ Real.sqrt X := by simpa using Real.sqrt_le_sqrt one
    have split : 18*(2*(X*μ)+5)/(Real.sqrt X*Real.sqrt λ₀) =
        (36*μ/Real.sqrt λ₀)*Real.sqrt X + (90/Real.sqrt λ₀)*(Real.sqrt X)⁻¹ := by
      calc
        _ = 18*(2*((Real.sqrt X)^2*μ)+5)/(Real.sqrt X*Real.sqrt λ₀) := by rw [Real.sq_sqrt Xpos.le]
        _ = _ := by field_simp [Xs.ne',ls.ne'] <;> ring
    rw [split]
    calc
      _ ≤ 17*Real.sqrt X + ((36*μ/Real.sqrt λ₀)*Real.sqrt X +
          (90/Real.sqrt λ₀)*(Real.sqrt X)⁻¹) := by linarith [sqrtOne]
      _ = _ := by field_simp [pp.ne',Xs.ne',ls.ne'] <;> ring
  · unfold correlationRatio
    rw [Finset.Icc_eq_empty_of_lt (Nat.lt_of_not_ge ab),Finset.sum_empty,norm_zero,zero_div]
    positivity

#print axioms correlationRatio_curvature
end Fleet687.ClassicalPairs
