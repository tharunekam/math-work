import ShiftedLogDual

/-! One derivative chain supplies all finite differences of log and all the
local curvature constants for its shifted B-process. The derivative of the
shifted phase is the negative of the next log derivative at an intermediate
point; the constants below hold uniformly as the shift tends to zero. -/

namespace Fleet687.ClassicalPairs
open Set Filter Topology

noncomputable def logJet : ℕ → ℝ → ℝ
  | 0 => Real.log
  | n+1 => fun x ↦ (-1:ℝ)^n*(n.factorial:ℝ)/x^(n+1)

theorem logJet_derivative (n : ℕ) {x : ℝ} (hx : 0<x) :
    HasDerivAt (logJet n) (logJet (n+1) x) x := by
  cases n with
  | zero => simpa [logJet,one_div] using Real.hasDerivAt_log hx.ne'
  | succ n =>
    have d := (hasDerivAt_const x ((-1:ℝ)^n*(n.factorial:ℝ))).div
      ((hasDerivAt_id x).pow (n+1)) (pow_ne_zero _ hx.ne')
    convert d using 1 <;>
      simp only [logJet,id_eq,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
        Nat.succ_sub_one,pow_succ,zero_mul,zero_sub,mul_one] <;>
      field_simp [hx.ne',pow_ne_zero n hx.ne'] <;> ring

noncomputable def shiftedJet (h : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (logJet n x-logJet n (x+h))/h

theorem shiftedJet_derivative {h x : ℝ} (hh : 0<h) (hx : 0<x) (n : ℕ) :
    HasDerivAt (shiftedJet h n) (shiftedJet h (n+1) x) x := by
  have right := (logJet_derivative n (show 0<x+h by linarith)).comp x ((hasDerivAt_id x).add_const h)
  simpa [shiftedJet,Function.comp_def] using ((logJet_derivative n hx).sub right).div_const h

theorem shiftedJet_mean_value {h x : ℝ} (hh : 0<h) (hx : 0<x) (n : ℕ) :
    ∃ y ∈ Icc x (x+h), shiftedJet h n x = -logJet (n+1) y := by
  obtain ⟨y,hy,eq⟩ := exists_hasDerivAt_eq_slope (logJet n) (logJet (n+1))
    (show x<x+h by linarith) (fun z hz ↦
      (logJet_derivative n (hx.trans_le hz.1)).continuousAt.continuousWithinAt)
    (fun z hz ↦ logJet_derivative n (hx.trans hz.1))
  refine ⟨y,⟨hy.1.le,hy.2.le⟩,?_⟩
  rw [eq,show x+h-x=h by ring]
  dsimp [shiftedJet]
  ring

theorem shiftedJet_iterated {h x : ℝ} (hh : 0<h) (hx : 0<x) (n : ℕ) :
    iteratedDeriv n (shiftedLog h) x=shiftedJet h n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have same : iteratedDeriv n (shiftedLog h) =ᶠ[nhds x] shiftedJet h n := by
      filter_upwards [Ioi_mem_nhds hx] with y hy using ih hy
    exact ((shiftedJet_derivative hh hx n).congr_of_eventuallyEq same).deriv

theorem shifted_curvature_range {h x : ℝ} (hh : 0<h) (h1 : h ≤ 1) (x1 : 1 ≤ x) (x2 : x ≤ 2) :
    2/27 ≤ -(iteratedDeriv 2 (shiftedLog h) x) ∧
      -(iteratedDeriv 2 (shiftedLog h) x) ≤ 2 ∧ |iteratedDeriv 3 (shiftedLog h) x| ≤ 6 := by
  have xp : 0<x := by linarith
  obtain ⟨y,hy,ey⟩ := shiftedJet_mean_value hh xp 2
  obtain ⟨z,hz,ez⟩ := shiftedJet_mean_value hh xp 3
  have y1 : 1 ≤ y := x1.trans hy.1
  have y3 : y ≤ 3 := by linarith [hy.2]
  have z1 : 1 ≤ z := x1.trans hz.1
  have y0 : 0<y := by linarith
  have z0 : 0<z := by linarith
  have e2 : -(iteratedDeriv 2 (shiftedLog h) x)=2/y^3 := by
    rw [shiftedJet_iterated hh xp 2,ey]
    norm_num [logJet,Nat.factorial]
  have e3 : iteratedDeriv 3 (shiftedLog h) x=6/z^4 := by
    rw [shiftedJet_iterated hh xp 3,ez]
    norm_num [logJet,Nat.factorial]
  rw [e2,e3,abs_of_nonneg (by positivity)]
  refine ⟨div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_,?_,?_⟩
  · simpa using pow_le_pow_left₀ y0.le y3 3
  · exact (div_le_iff₀ (by positivity)).2 (by nlinarith [one_le_pow₀ y1 (n:=3)])
  · exact (div_le_iff₀ (by positivity)).2 (by nlinarith [one_le_pow₀ z1 (n:=4)])

#print axioms logJet_derivative
#print axioms shifted_curvature_range
end Fleet687.ClassicalPairs
