import StationaryModeBlock
import LogStationaryIntegral
import StationaryFrequencyBands
import ConjugateLogStationary

namespace Fleet687.ClassicalPairs
open Finset MeasureTheory

/-- Apply the interior logarithmic stationary approximation at every integer
mode simultaneously. Abel summation leaves the unweighted dual logarithmic
prefix bound D and the sum of the individual approximation errors. -/
theorem log_stationary_modes {a b L U T D : ℝ} {l r : ℕ} (ab : a ≤ b)
    (a1 : 1 ≤ a) (b2 : b ≤ 2) (lp : 0 < L) (u1 : 1 ≤ U) (param : U = 2*Real.pi*T)
    (l1 : 1 ≤ l) (lr : l ≤ r)
    (inside : ∀ n ∈ Icc l r, 1/b+2*U^(-(2:ℝ)/5) ≤ L*n ∧ L*n ≤ 1/a-2*U^(-(2:ℝ)/5))
    (short : ∀ n, l ≤ n → n ≤ r → ‖∑ j ∈ Icc l n, windowLog T j‖ ≤ D) :
    ‖∑ n ∈ Icc l r, ∫ x in a..b, cisPhase (U*(Real.log x-(L*n)*x))‖ ≤
      10*(((L*l)⁻¹/Real.sqrt U)*D)+((Icc l r).card:ℝ)*(44*U^(-(3:ℝ)/5)) := by
  let v := fun n : ℕ ↦ L*n
  let z := fun n : ℕ ↦ (v n)⁻¹
  let w := fun n : ℕ ↦ z n/Real.sqrt U
  let e := fun n : ℕ ↦ cisPhase (U*(Real.log (z n)-v n*z n))
  let A := fresnelBlock (-1) (U^((1:ℝ)/10))
  let J := fun n : ℕ ↦ ∫ x in a..b, cisPhase (U*(Real.log x-v n*x))
  have up : 0 < U := by linarith
  have vp {n : ℕ} (nl : l ≤ n) : 0 < v n := by
    have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (l1.trans nl)
    exact mul_pos lp (by exact_mod_cast hn)
  have wn (n : ℕ) (nl : l ≤ n) (_nr : n ≤ r) : 0 ≤ w n :=
    div_nonneg (inv_nonneg.mpr (vp nl).le) (Real.sqrt_nonneg _)
  have wa (n : ℕ) (nl : l ≤ n) (_nr : n < r) : w (n+1) ≤ w n := by
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    change (L*((n+1:ℕ):ℝ))⁻¹ ≤ (L*n)⁻¹
    apply inv_anti₀ (vp nl)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ n) lp.le
  have es (n : ℕ) (nl : l ≤ n) (nr : n ≤ r) : ‖∑ j ∈ Icc l n, e j‖ ≤ D := by
    dsimp only [e,z,v]
    rw [param,conjugate_log_prefix_norm T lp l1]
    exact short n nl nr
  have ca : ‖A‖ ≤ 10 :=
    fresnelBlock_bound (Or.inr rfl) (Real.one_le_rpow u1 (by norm_num))
  have ap (n : ℕ) (hn : n ∈ Icc l r) : ‖J n-A*((w n:ℂ)*e n)‖ ≤ 44*U^(-(3:ℝ)/5) := by
    have vpos := vp (mem_Icc.mp hn).1
    have qp : 0 ≤ U^(-(2:ℝ)/5) := (Real.rpow_pos_of_pos up _).le
    have xpos {x : ℝ} (hx : x ∈ Set.Icc a b) : 0 < x := by linarith [hx.1]
    have dg (x : ℝ) (hx : x ∈ Set.Icc a b) : HasDerivAt (fun y : ℝ ↦ 1/y) (-(1/x^2)) x := by
      convert (hasDerivAt_const x (1:ℝ)).div (hasDerivAt_id x) (xpos hx).ne' using 1 <;> simp <;> ring
    have bd (x : ℝ) (hx : x ∈ Set.Icc a b) : |-(1/x^2)| ≤ 1 := by
      rw [abs_neg,abs_of_nonneg (by positivity)]
      exact (div_le_iff₀ (sq_pos_of_pos (xpos hx))).2 (by nlinarith [a1.trans hx.1])
    obtain ⟨x,hx,slope⟩ := interior_stationary (fun y : ℝ ↦ 1/y) (fun y ↦ -(1/y^2))
      ab (by norm_num : (0:ℝ)<1) (mul_nonneg (by norm_num : (0:ℝ)≤2) qp) dg bd
      (by simpa [v] using (inside n hn).1) (by simpa [v] using (inside n hn).2)
    have zz : x = z n := by
      change 1/x = v n at slope
      rw [one_div] at slope
      exact (inv_inv x).symm.trans (congrArg Inv.inv slope)
    rw [zz] at hx
    have lo := hx.1
    have hi := hx.2
    have z1 : 1 ≤ z n := by linarith
    have z2 : z n ≤ 2 := by linarith
    have margin := mul_le_mul_of_nonneg_right z2 qp
    have t := normalized_log_stationary up a1 b2 z1 z2 (by linarith) (by linarith)
    have iz : (z n)⁻¹ = v n := inv_inv _
    have vz : v n*z n = 1 := mul_inv_cancel₀ vpos.ne'
    rw [iz] at t
    have phase : e n = cisPhase (U*(Real.log (z n)-1)) := by simp only [e,vz]
    have scaled : A*((w n:ℂ)*cisPhase (U*(Real.log (z n)-1))) =
        cisPhase (U*(Real.log (z n)-1))*(w n • A) := by rw [Complex.real_smul]; ring
    rw [phase,scaled]
    exact t
  exact stationary_mode_block J e w lr wn wa es ca ap

#print axioms log_stationary_modes
end Fleet687.ClassicalPairs
