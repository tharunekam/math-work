import Mathlib

noncomputable section

open scoped BigOperators

namespace WastlundSlitHolding

/-- Denominator after the substitution u = 4w/(1+w)^2. -/
def denominator (a : ℝ) (w : ℂ) : ℂ := 1 + 2 * (1 - 2 * (a : ℂ)) * w + w^2

def holding (a : ℝ) (w : ℂ) : ℂ := (1+w)^2 / denominator a w

def bound (R : ℝ) : ℝ := ((1+R)/(1-R))^2

/-- The two linear factors have conjugate unit-circle coefficients, including at 0 and 1. -/
theorem unit_pair {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖star z‖ = 1 ∧
      ∀ w : ℂ, denominator a w = (1-z*w)*(1-star z*w) := by
  let c : ℝ := 2*a-1
  let s : ℝ := Real.sqrt (1-c^2)
  let z : ℂ := ⟨c,s⟩
  let v : ℂ := ⟨c,-s⟩
  have hs : s^2 = 1-c^2 := by
    apply Real.sq_sqrt
    dsimp [c]
    nlinarith [mul_nonneg ha (sub_nonneg.mpr ha')]
  have hzsq : ‖z‖^2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change c*c + s*s = 1
    nlinarith only [hs]
  have hvsq : ‖v‖^2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change c*c + (-s)*(-s) = 1
    nlinarith only [hs]
  have hzv : z*v = 1 := by
    apply Complex.ext
    · change c*c - s*(-s) = 1
      nlinarith only [hs]
    · change c*(-s)+s*c = 0
      ring
  have hsum : z+v = ((2*c : ℝ) : ℂ) := by
    apply Complex.ext
    · change c+c = 2*c
      ring
    · change s+(-s) = 0
      ring
  have hv : star z = v := rfl
  refine ⟨z, ?_, ?_, ?_⟩
  · nlinarith [norm_nonneg z]
  · rw [hv]
    nlinarith [norm_nonneg v]
  · intro w
    rw [hv]
    calc
      denominator a w = 1-(z+v)*w+(z*v)*w^2 := by
        rw [hsum, hzv]
        unfold denominator
        dsimp [c]
        push_cast
        ring
      _ = (1-z*w)*(1-v*w) := by ring

private theorem factor_lower {z w : ℂ} {R : ℝ} (hz : ‖z‖ = 1) (hw : ‖w‖ ≤ R) :
    1-R ≤ ‖1-z*w‖ := by
  have ht := norm_add_le (1-z*w) (z*w)
  rw [sub_add_cancel, norm_one, norm_mul, hz, one_mul] at ht
  linarith

/-- The slit holding factor is defined and uniformly bounded on each smaller closed disk. -/
theorem holding_bound {a R : ℝ} {w : ℂ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hw : ‖w‖ ≤ R) (hR : R < 1) :
    denominator a w ≠ 0 ∧ ‖holding a w‖ ≤ bound R := by
  obtain ⟨z, hz, hv, hpair⟩ := unit_pair ha ha'
  have hpos : 0 < 1-R := sub_pos.mpr hR
  have hd : (1-R)^2 ≤ ‖denominator a w‖ := by
    rw [hpair, norm_mul, pow_two]
    exact mul_le_mul (factor_lower hz hw) (factor_lower hv hw) hpos.le (norm_nonneg _)
  have hdp : 0 < ‖denominator a w‖ := lt_of_lt_of_le (sq_pos_of_pos hpos) hd
  have hu : ‖(1:ℂ)+w‖ ≤ 1+R := by
    have ht := norm_add_le (1:ℂ) w
    rw [norm_one] at ht
    linarith
  refine ⟨norm_pos_iff.mp hdp, ?_⟩
  rw [holding, bound, norm_div, norm_pow, div_pow]
  apply (div_le_div_iff₀ hdp (sq_pos_of_pos hpos)).mpr
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hu 2)
    (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left hd (sq_nonneg _))

/-- Ordered product along one finite holding path. -/
def path (w : ℂ) : List ℝ → ℂ
  | [] => 1
  | a :: xs => holding a w * path w xs

theorem path_bound {w : ℂ} {R : ℝ} (hw : ‖w‖ ≤ R) (hR : R < 1) (xs : List ℝ) :
    (∀ a ∈ xs, 0 ≤ a ∧ a ≤ 1) → ‖path w xs‖ ≤ (bound R)^xs.length := by
  induction xs with
  | nil => simp [path]
  | cons a xs ih =>
    intro h
    obtain ⟨ha, ha'⟩ := h a (by simp)
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    calc
      ‖path w (a::xs)‖ = ‖holding a w‖ * ‖path w xs‖ := by rw [path, norm_mul]
      _ ≤ bound R * (bound R)^xs.length := mul_le_mul
        (holding_bound ha ha' hw hR).2 ht (norm_nonneg _) (sq_nonneg _)
      _ = (bound R)^(a::xs).length := by rw [List.length_cons, pow_succ, mul_comm]

/-- Convex mixtures of paths of length at most L have the common path bound B^L. -/
theorem mixture_bound {ι : Type*} [Fintype ι] (paths : ι → List ℝ) (weights : ι → ℝ)
    {L : ℕ} {w : ℂ} {R : ℝ} (hw : ‖w‖ ≤ R) (hR : R < 1)
    (hcoeff : ∀ i, ∀ a ∈ paths i, 0 ≤ a ∧ a ≤ 1) (hlen : ∀ i, (paths i).length ≤ L)
    (hweights : ∀ i, 0 ≤ weights i) (hsum : ∑ i, weights i = 1) :
    ‖∑ i, (weights i : ℂ)*path w (paths i)‖ ≤ (bound R)^L := by
  classical
  have hR0 : 0 ≤ R := (norm_nonneg w).trans hw
  have hr : 1 ≤ (1+R)/(1-R) := (one_le_div (sub_pos.mpr hR)).mpr (by linarith)
  have hb : 1 ≤ bound R := by
    unfold bound
    nlinarith [sq_nonneg ((1+R)/(1-R)-1)]
  calc
    _ ≤ ∑ i, ‖(weights i : ℂ)*path w (paths i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, weights i*(bound R)^L := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hweights i)]
      exact mul_le_mul_of_nonneg_left
        ((path_bound hw hR (paths i) (hcoeff i)).trans (pow_le_pow_right₀ hb (hlen i)))
        (hweights i)
    _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]

end WastlundSlitHolding
