import Mathlib

/-! # Polynomial recurrence of every positive real monomial

For every positive integer degree s, every real coefficient α and every accuracy
denominator Q≥1 have a positive integer r≤Q^(2^(6s+2)) with
|α r^s−z|≤1/Q for an integer z. A second statement gives an integer horizon
using the exact overlap sums and products. All supported interval differences
have strictly positive integer shifts; their possible endpoint losses are
included at each step.

The Fejér kernel and van der Corput estimates use the fleet's direct
finite-interval proofs for Erdős 138. The final variable-order step uses mixed
forward differences of polynomial powers over a commutative ring. -/

namespace OMA.PowerRecurrence.MixedDifferences
open Finset
open scoped BigOperators

variable {R : Type*} [CommRing R]

def shiftDiff (d : R) : (R → R) →ₗ[R] (R → R) where
  toFun f := fun x => f (x+d)-f x
  map_add' f g := by funext x; simp; ring
  map_smul' c f := by funext x; simp [mul_sub]

noncomputable def differences : List R → (R → R) →ₗ[R] (R → R)
  | [] => LinearMap.id
  | d :: ds => (differences ds).comp (shiftDiff d)

private theorem shift_pow (d : R) (n : ℕ) :
    shiftDiff d (fun x : R => x^(n+1)) =
      ∑ j ∈ range (n+1), (((n+1).choose j : R)*d^(n+1-j)) • (fun x : R => x^j) := by
  classical
  funext x
  change (x+d)^(n+1)-x^(n+1) = _
  rw [add_pow, sum_range_succ]
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
    add_sub_cancel_right, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply sum_congr rfl
  intro j _
  ring

private theorem diff_lower_top (ds : List R) :
    (∀ j : ℕ, j < ds.length → differences ds (fun x : R => x^j) = 0) ∧
      differences ds (fun x : R => x^ds.length) =
        fun _ => (ds.length.factorial : R)*ds.prod := by
  classical
  induction ds with
  | nil =>
      constructor
      · intro j hj
        simp at hj
      · funext x
        simp [differences]
  | cons d ds ih =>
      obtain ⟨low, top⟩ := ih
      constructor
      · intro j hj
        cases j with
        | zero =>
          change differences ds (shiftDiff d (fun x : R => x^0)) = 0
          have vanish : shiftDiff d (fun x : R => x^0) = 0 := by
            funext x
            simp [shiftDiff]
          rw [vanish, map_zero]
        | succ j =>
          change differences ds (shiftDiff d (fun x : R => x^(j+1))) = 0
          rw [shift_pow, map_sum]
          apply sum_eq_zero
          intro i hi
          have small : i < ds.length := by
            have h := mem_range.mp hi
            simp only [List.length_cons] at hj
            omega
          rw [map_smul, low i small, smul_zero]
      · change differences ds (shiftDiff d (fun x : R => x^(ds.length+1))) =
          fun _ => (((ds.length+1).factorial : ℕ) : R)*(d*ds.prod)
        rw [shift_pow, map_sum, sum_range_succ]
        have smalls : (∑ j ∈ range ds.length,
            differences ds ((((ds.length+1).choose j : R)*d^(ds.length+1-j)) •
              (fun x : R => x^j))) = 0 := by
          apply sum_eq_zero
          intro j hj
          rw [map_smul, low j (mem_range.mp hj), smul_zero]
        rw [smalls, zero_add, map_smul, top]
        funext x
        simp [Nat.factorial_succ]
        ring

theorem mixed_power_top (ds : List R) (x : R) :
    differences ds (fun t : R => t^ds.length) x =
      (ds.length.factorial : R)*ds.prod :=
  congrFun (diff_lower_top ds).2 x

private theorem differences_shift_commute (ds : List R) (d : R) (f : R → R) :
    differences ds (shiftDiff d f) = shiftDiff d (differences ds f) := by
  induction ds generalizing f with
  | nil => rfl
  | cons a ds ih =>
      change differences ds (shiftDiff a (shiftDiff d f)) =
        shiftDiff d (differences ds (shiftDiff a f))
      rw [← ih]
      congr 1
      funext x
      change (f (x+a+d)-f (x+a))-(f (x+d)-f x) =
        (f (x+d+a)-f (x+d))-(f (x+a)-f x)
      rw [show x+a+d=x+d+a by abel]
      abel

/-- The authentic value at zero gives the phase intercept, independently
of the actual signed or repeated shifts that were selected. -/
theorem mixed_power_affine (ds : List R) (x : R) :
    differences ds (fun t : R => t^(ds.length+1)) x =
      differences ds (fun t : R => t^(ds.length+1)) 0 +
        ((ds.length+1).factorial : R)*ds.prod*x := by
  let f : R → R := fun t => t^(ds.length+1)
  have top := mixed_power_top (x::ds) (0:R)
  change differences ds (shiftDiff x f) 0 =
    ((ds.length+1).factorial : R)*(x*ds.prod) at top
  rw [differences_shift_commute] at top
  change differences ds f (0+x)-differences ds f 0 =
    ((ds.length+1).factorial : R)*(x*ds.prod) at top
  rw [zero_add] at top
  change differences ds f x = differences ds f 0 + _
  linear_combination top

end OMA.PowerRecurrence.MixedDifferences


namespace OMA.PowerRecurrence
open Finset
open scoped BigOperators

noncomputable def recurPhase (x : ℝ) : ℂ :=
  Complex.exp (↑(2 * Real.pi * x) * Complex.I)

theorem norm_recurPhase (x : ℝ) : ‖recurPhase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

private lemma e_zero : recurPhase 0 = 1 := by
  simp [recurPhase]

theorem recurPhase_add (x y : ℝ) : recurPhase (x + y) = recurPhase x * recurPhase y := by
  rw [recurPhase, recurPhase, recurPhase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem recurPhase_nat_mul (n : ℕ) (x : ℝ) : recurPhase ((n : ℝ) * x) = (recurPhase x) ^ n := by
  rw [recurPhase, recurPhase, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma e_int (m : ℤ) : recurPhase (m : ℝ) = 1 := by
  rw [recurPhase]
  have h : (↑(2 * Real.pi * (m : ℝ)) * Complex.I : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I m

private lemma e_sub_int (x : ℝ) (m : ℤ) : recurPhase (x - (m : ℝ)) = recurPhase x := by
  have h : recurPhase x = recurPhase (x - (m : ℝ)) * recurPhase (m : ℝ) := by
    rw [← recurPhase_add]
    congr 1
    ring
  rw [h, e_int, mul_one]

private lemma conj_e (x : ℝ) : starRingEnd ℂ (recurPhase x) = recurPhase (-x) := by
  rw [recurPhase, recurPhase, ← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private lemma mul_conj_e (x y : ℝ) : recurPhase x * starRingEnd ℂ (recurPhase y) = recurPhase (x - y) := by
  rw [conj_e, ← recurPhase_add, sub_eq_add_neg]

private lemma norm_sq_eq_re_mul_conj (z : ℂ) : ‖z‖ ^ 2 = (z * starRingEnd ℂ z).re := by
  rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma norm_add_sq_complex (z w : ℂ) :
    ‖z + w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 + 2 * (w * starRingEnd ℂ z).re := by
  rw [norm_sq_eq_re_mul_conj, norm_sq_eq_re_mul_conj, norm_sq_eq_re_mul_conj]
  have hconj : (z * starRingEnd ℂ w).re = (w * starRingEnd ℂ z).re := by
    rw [← Complex.conj_re (w * starRingEnd ℂ z)]
    simp [mul_comm]
  have hexp : (z + w) * starRingEnd ℂ (z + w) =
      z * starRingEnd ℂ z + w * starRingEnd ℂ w + z * starRingEnd ℂ w + w * starRingEnd ℂ z := by
    rw [map_add]
    ring
  rw [hexp]
  simp only [Complex.add_re]
  linarith

/-- Lower bound `4 * |t - round t| ≤ ‖recurPhase t - 1‖`. -/
private lemma four_mul_dist_le_norm_e_sub_one (t : ℝ) :
    4 * |t - (round t : ℝ)| ≤ ‖recurPhase t - 1‖ := by
  set u : ℝ := t - (round t : ℝ) with hu_def
  have heu : recurPhase t = recurPhase u := (e_sub_int t (round t)).symm
  rw [heu]
  have hsq : ‖recurPhase u - 1‖ ^ 2 = 4 * Real.sin (Real.pi * u) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero,
      recurPhase, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have h1 : Real.sin (2 * Real.pi * u) ^ 2 + Real.cos (2 * Real.pi * u) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq (2 * Real.pi * u)
    have h2 : Real.cos (2 * Real.pi * u) = 2 * Real.cos (Real.pi * u) ^ 2 - 1 := by
      have := Real.cos_two_mul (Real.pi * u)
      simpa [mul_assoc] using this
    have h3 : Real.sin (Real.pi * u) ^ 2 + Real.cos (Real.pi * u) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq (Real.pi * u)
    nlinarith
  have hnorm_eq : ‖recurPhase u - 1‖ = 2 * |Real.sin (Real.pi * u)| := by
    have h1 : ‖recurPhase u - 1‖ ^ 2 = (2 * |Real.sin (Real.pi * u)|) ^ 2 := by
      rw [hsq, mul_pow, sq_abs]
      ring
    have h2 : 0 ≤ ‖recurPhase u - 1‖ := norm_nonneg _
    have h3 : 0 ≤ 2 * |Real.sin (Real.pi * u)| := by positivity
    nlinarith
  rw [hnorm_eq]
  have hu_le : |u| ≤ 1 / 2 := abs_sub_round t
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin_abs : |Real.sin (Real.pi * u)| = Real.sin (Real.pi * |u|) := by
    rcases le_total 0 u with hu0 | hu0
    · have hu_half : u ≤ 1 / 2 := by rw [← abs_of_nonneg hu0]; exact hu_le
      rw [abs_of_nonneg hu0, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
    · have hneg : 0 ≤ -u := by linarith
      have hneg_le : -u ≤ 1 / 2 := by rw [← abs_of_nonpos hu0]; exact hu_le
      have hsin_nn : 0 ≤ Real.sin (Real.pi * (-u)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
      rw [abs_of_nonpos hu0]
      have heq : Real.sin (Real.pi * u) = -Real.sin (Real.pi * (-u)) := by
        rw [mul_neg, Real.sin_neg, neg_neg]
      rw [heq, abs_neg, abs_of_nonneg hsin_nn]
  rw [hsin_abs]
  have hle : 2 / Real.pi * (Real.pi * |u|) ≤ Real.sin (Real.pi * |u|) :=
    Real.mul_le_sin (by positivity) (by nlinarith)
  have hsimp : 2 / Real.pi * (Real.pi * |u|) = 2 * |u| := by
    field_simp [hpi.ne']
  linarith

/-- Geometric sum bound for unimodular exponential sums. -/
theorem geom_phase_le {t δ : ℝ} (hδ : 0 < δ) (hdist : δ ≤ |t - (round t : ℝ)|)
    (N : ℕ) :
    ‖∑ k ∈ range N, recurPhase ((k : ℝ) * t)‖ ≤ (2 * δ)⁻¹ := by
  have hsum : ∑ k ∈ range N, recurPhase ((k : ℝ) * t) = ∑ k ∈ range N, (recurPhase t) ^ k := by
    refine Finset.sum_congr rfl fun k _ => recurPhase_nat_mul k t
  rw [hsum]
  have h4δ : 4 * δ ≤ ‖recurPhase t - 1‖ :=
    le_trans (by linarith) (four_mul_dist_le_norm_e_sub_one t)
  have hne : recurPhase t ≠ 1 := by
    intro heq
    rw [heq, sub_self, norm_zero] at h4δ
    linarith
  rw [geom_sum_eq hne, norm_div]
  have hnum : ‖(recurPhase t) ^ N - 1‖ ≤ 2 := by
    calc ‖(recurPhase t) ^ N - 1‖ ≤ ‖(recurPhase t) ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖recurPhase t‖ ^ N + 1 := by rw [norm_pow, norm_one]
      _ = 2 := by rw [norm_recurPhase, one_pow]; norm_num
  have hdiv : ‖(recurPhase t) ^ N - 1‖ / ‖recurPhase t - 1‖ ≤ 2 / (4 * δ) := by
    calc ‖(recurPhase t) ^ N - 1‖ / ‖recurPhase t - 1‖ ≤ 2 / ‖recurPhase t - 1‖ :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ 2 / (4 * δ) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) h4δ
  have h24 : (2 : ℝ) / (4 * δ) = (2 * δ)⁻¹ := by
    field_simp [hδ.ne']
    ring
  linarith

/-- Expansion of the unnormalized Fejér kernel `‖∑_{k < H} recurPhase(k t)‖ ^ 2`. -/
theorem fejer_phase_expand (H : ℕ) (t : ℝ) :
    ‖∑ k ∈ range H, recurPhase ((k : ℝ) * t)‖ ^ 2 =
      (H : ℝ) + 2 * ∑ h ∈ Icc 1 (H - 1), ((H - h : ℕ) : ℝ) * (recurPhase ((h : ℝ) * t)).re := by
  induction H with
  | zero =>
    simp
  | succ H ih =>
    rw [Finset.sum_range_succ, norm_add_sq_complex, ih, norm_recurPhase, one_pow]
    have hcross : (recurPhase ((H : ℝ) * t) * starRingEnd ℂ (∑ k ∈ range H, recurPhase ((k : ℝ) * t))).re =
        ∑ h ∈ Icc 1 H, (recurPhase ((h : ℝ) * t)).re := by
      rw [map_sum, Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_bij (fun k _ => H - k) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_range] at hk
        rw [Finset.mem_Icc]
        omega
      · intro k₁ hk₁ k₂ hk₂ heq
        rw [Finset.mem_range] at hk₁ hk₂
        omega
      · intro h hh
        rw [Finset.mem_Icc] at hh
        refine ⟨H - h, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k hk
        rw [Finset.mem_range] at hk
        rw [mul_conj_e]
        congr 2
        have hsub : ((H - k : ℕ) : ℝ) = (H : ℝ) - (k : ℝ) := Nat.cast_sub (le_of_lt hk)
        rw [hsub]
        ring
    rw [hcross]
    rcases H with _ | H
    · simp
    · have hIcc : Icc 1 (H + 1) = insert (H + 1) (Icc 1 H) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : H + 1 ∉ Icc 1 H := by
        simp only [Finset.mem_Icc]
        omega
      have htsub : H + 1 + 1 - 1 = H + 1 := by omega
      have htsub' : H + 1 - 1 = H := by omega
      rw [htsub, htsub', hIcc, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]
      have hsum_add : ∑ h ∈ Icc 1 H, (((H + 1 + 1 - h : ℕ) : ℝ) * (recurPhase ((h : ℝ) * t)).re) =
          (∑ h ∈ Icc 1 H, ((H + 1 - h : ℕ) : ℝ) * (recurPhase ((h : ℝ) * t)).re) +
          ∑ h ∈ Icc 1 H, (recurPhase ((h : ℝ) * t)).re := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun h hh => ?_
        rw [Finset.mem_Icc] at hh
        have hcast : ((H + 1 + 1 - h : ℕ) : ℝ) = ((H + 1 - h : ℕ) : ℝ) + 1 := by
          have : H + 1 + 1 - h = (H + 1 - h) + 1 := by omega
          rw [this, Nat.cast_add, Nat.cast_one]
        rw [hcast]
        ring
      rw [hsum_add]
      have hlast : ((H + 1 + 1 - (H + 1) : ℕ) : ℝ) = 1 := by
        have : H + 1 + 1 - (H + 1) = 1 := by omega
        rw [this, Nat.cast_one]
      rw [hlast]
      push_cast
      ring


private lemma offDiagPhase (f : ℕ → ℝ) {K:ℝ} {D R j k:ℕ}
    (hDR:D≤R) (hjk:j<k) (hkD:k<D)
    (hc:‖∑ n ∈ Icc 1 (R-(k-j)), recurPhase (f (n+(k-j))-f n)‖≤K) :
    let a:ℕ→ℂ:=fun r=>if 1≤r ∧ r≤R then recurPhase (f r) else 0
    (∑ m ∈ Icc 1 (R+D-1), a (m-j)*starRingEnd ℂ (a (m-k))).re≤K := by
  intro a
  set d : ℕ := k - j with hd_def
  have hd_pos : 1 ≤ d := by omega
  have hd_lt : d < D := by omega
  have hsub : Icc (k + 1) (j + R) ⊆ Icc 1 (R + D - 1) := by
    intro m hm
    rw [Finset.mem_Icc] at hm ⊢
    omega
  have hsum_eq : ∑ m ∈ Icc 1 (R + D - 1), a (m - j) * starRingEnd ℂ (a (m - k)) =
      ∑ m ∈ Icc (k + 1) (j + R), a (m - j) * starRingEnd ℂ (a (m - k)) := by
    refine (Finset.sum_subset hsub ?_).symm
    intro m hm hnot
    rw [Finset.mem_Icc] at hm hnot
    have hcase : m ≤ k ∨ j + R < m := by omega
    rcases hcase with hmk | hmj
    · have ha0 : a (m - k) = 0 := by
        simp only [a]
        rw [if_neg]
        omega
      simp [ha0]
    · have ha0 : a (m - j) = 0 := by
        simp only [a]
        rw [if_neg]
        omega
      simp [ha0]
  rw [hsum_eq]
  have ident : ∑ m ∈ Icc (k+1) (j+R), a (m-j)*starRingEnd ℂ (a (m-k)) =
      ∑ n ∈ Icc 1 (R-d), recurPhase (f (n+d)-f n) := by
    refine Finset.sum_bij (fun m _=>m-k) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_Icc] at hm ⊢
      omega
    · intro m hm m' hm' eq
      rw [Finset.mem_Icc] at hm hm'
      omega
    · intro n hn
      rw [Finset.mem_Icc] at hn
      refine ⟨n+k,Finset.mem_Icc.mpr (by omega),by omega⟩
    · intro m hm
      rw [Finset.mem_Icc] at hm
      have first:1 ≤ m - j ∧ m - j ≤ R := by omega
      have second:1 ≤ m - k ∧ m - k ≤ R := by omega
      have rep:m-j=m-k+d := by omega
      have left : a (m-j)=recurPhase (f (m-j)) := if_pos first
      have right : a (m-k)=recurPhase (f (m-k)) := if_pos second
      rw [left,right,mul_conj_e,rep]
  rw [ident]
  exact (Complex.re_le_norm _).trans hc

private lemma diag_eq {f : ℕ → ℝ} {D R j : ℕ} (hjD : j < D) :
    let a : ℕ → ℂ := fun r => if 1 ≤ r ∧ r ≤ R then recurPhase (f r) else 0
    (∑ m ∈ Icc 1 (R + D - 1), a (m - j) * starRingEnd ℂ (a (m - j))).re = (R : ℝ) := by
  intro a
  have hsub : Icc (j + 1) (j + R) ⊆ Icc 1 (R + D - 1) := by
    intro m hm
    rw [Finset.mem_Icc] at hm ⊢
    omega
  have hsum_eq : ∑ m ∈ Icc 1 (R + D - 1), a (m - j) * starRingEnd ℂ (a (m - j)) =
      ∑ m ∈ Icc (j + 1) (j + R), (1 : ℂ) := by
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_Icc] at hm
      have hcond : 1 ≤ m - j ∧ m - j ≤ R := by omega
      simp only [a, if_pos hcond, mul_conj_e, sub_self, e_zero]
    · intro m hm hnot
      rw [Finset.mem_Icc] at hm hnot
      have ha0 : a (m - j) = 0 := by
        simp only [a]
        rw [if_neg]
        omega
      simp [ha0]
  rw [hsum_eq, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
  have hcard : j + R + 1 - (j + 1) = R := by omega
  rw [hcard, Complex.natCast_re]

/-- Shifted sum identity for the supported sequence `a`. -/
private lemma shifted_sum_eq {f : ℕ → ℝ} {D R j : ℕ} (hjD : j < D) :
    let a : ℕ → ℂ := fun r => if 1 ≤ r ∧ r ≤ R then recurPhase (f r) else 0
    ∑ m ∈ Icc 1 (R + D - 1), a (m - j) = ∑ r ∈ Icc 1 R, recurPhase (f r) := by
  intro a
  have hsub : Icc (j + 1) (j + R) ⊆ Icc 1 (R + D - 1) := by
    intro m hm
    rw [Finset.mem_Icc] at hm ⊢
    omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_bij (fun m _ => m - j) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_Icc] at hm ⊢
      omega
    · intro m₁ hm₁ m₂ hm₂ heq
      rw [Finset.mem_Icc] at hm₁ hm₂
      omega
    · intro r hr
      rw [Finset.mem_Icc] at hr
      refine ⟨r + j, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro m hm
      rw [Finset.mem_Icc] at hm
      have hcond : 1 ≤ m - j ∧ m - j ≤ R := by omega
      simp only [a, if_pos hcond]
  · intro m hm hnot
    rw [Finset.mem_Icc] at hm hnot
    simp only [a]
    rw [if_neg]
    omega

private lemma sq_sum_le_card_mul_sum_sq_h1 {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h : (0 : ℝ) ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    simp only [sub_sq, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

theorem phase_van_der_corput (f:ℕ→ℝ) {K:ℝ} {D R:ℕ}
    (hK:0≤K) (hD:1≤D) (hDR:D≤R)
    (hc:∀ d ∈ Icc 1 (D-1), ‖∑ n ∈ Icc 1 (R-d), recurPhase (f (n+d)-f n)‖≤K) :
    ((D:ℝ)*‖∑ n ∈ Icc 1 R, recurPhase (f n)‖)^2≤
      ((R+D:ℕ):ℝ)*((D:ℝ)*(R:ℝ)+(D:ℝ)^2*K) := by
  set S : ℂ := ∑ r ∈ Icc 1 R, recurPhase (f r) with hS_def
  set a : ℕ → ℂ := fun r => if 1 ≤ r ∧ r ≤ R then recurPhase (f r) else 0
  have hDS : (D : ℂ) * S = ∑ m ∈ Icc 1 (R + D - 1), ∑ j ∈ range D, a (m - j) := by
    rw [Finset.sum_comm]
    have hterm : ∀ j ∈ range D, ∑ m ∈ Icc 1 (R + D - 1), a (m - j) = S :=
      fun j hj => shifted_sum_eq (f:=f) (Finset.mem_range.mp hj)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hnorm_DS : (D : ℝ) * ‖S‖ = ‖∑ m ∈ Icc 1 (R + D - 1), ∑ j ∈ range D, a (m - j)‖ := by
    rw [← hDS, norm_mul, Complex.norm_natCast]
  have hcs : ((D : ℝ) * ‖S‖) ^ 2 ≤
      ((Icc 1 (R + D - 1)).card : ℝ) *
        ∑ m ∈ Icc 1 (R + D - 1), ‖∑ j ∈ range D, a (m - j)‖ ^ 2 := by
    rw [hnorm_DS]
    calc ‖∑ m ∈ Icc 1 (R + D - 1), ∑ j ∈ range D, a (m - j)‖ ^ 2
        ≤ (∑ m ∈ Icc 1 (R + D - 1), ‖∑ j ∈ range D, a (m - j)‖) ^ 2 := by
          gcongr
          exact norm_sum_le _ _
      _ ≤ ((Icc 1 (R + D - 1)).card : ℝ) *
            ∑ m ∈ Icc 1 (R + D - 1), ‖∑ j ∈ range D, a (m - j)‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq_h1 _ _
  have hcard_le : ((Icc 1 (R + D - 1)).card : ℝ) ≤ ((R + D : ℕ) : ℝ) := by
    rw [Nat.card_Icc]
    exact_mod_cast (show R + D - 1 + 1 - 1 ≤ R + D by omega)
  have hexpand : ∑ m ∈ Icc 1 (R + D - 1), ‖∑ j ∈ range D, a (m - j)‖ ^ 2 =
      ∑ j ∈ range D, ∑ k ∈ range D,
        (∑ m ∈ Icc 1 (R + D - 1), a (m - j) * starRingEnd ℂ (a (m - k))).re := by
    have hinner : ∀ m ∈ Icc 1 (R + D - 1),
        ‖∑ j ∈ range D, a (m - j)‖ ^ 2 =
          ∑ j ∈ range D, ∑ k ∈ range D, (a (m - j) * starRingEnd ℂ (a (m - k))).re := by
      intro m _
      rw [norm_sq_eq_re_mul_conj, map_sum, Finset.sum_mul, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Complex.re_sum]
    rw [Finset.sum_congr rfl hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.re_sum]
  have hdouble_le :
      ∑ j ∈ range D, ∑ k ∈ range D,
        (∑ m ∈ Icc 1 (R + D - 1), a (m - j) * starRingEnd ℂ (a (m - k))).re ≤
      (D : ℝ) * (R : ℝ) + (D : ℝ) ^ 2 * K := by
    have hrow : ∀ j ∈ range D,
        ∑ k ∈ range D,
          (∑ m ∈ Icc 1 (R + D - 1), a (m - j) * starRingEnd ℂ (a (m - k))).re ≤
        (R : ℝ) + (D : ℝ) * K := by
      intro j hj
      have hjD : j < D := Finset.mem_range.mp hj
      have hterm : ∀ k ∈ range D,
          (∑ m ∈ Icc 1 (R + D - 1), a (m - j) * starRingEnd ℂ (a (m - k))).re ≤
            if k = j then (R : ℝ) else K := by
        intro k hk
        have hkD : k < D := Finset.mem_range.mp hk
        by_cases hkj : k = j
        · subst hkj
          rw [if_pos rfl]
          exact le_of_eq (diag_eq (f:=f) hjD)
        · rw [if_neg hkj]
          rcases lt_or_gt_of_ne hkj with hlt | hgt
          · have hsym : (∑ m ∈ Icc 1 (R + D - 1), a (m - j) * starRingEnd ℂ (a (m - k))).re =
                (∑ m ∈ Icc 1 (R + D - 1), a (m - k) * starRingEnd ℂ (a (m - j))).re := by
              rw [← Complex.conj_re]
              congr 1
              rw [map_sum]
              refine Finset.sum_congr rfl fun m _ => ?_
              simp [mul_comm]
            rw [hsym]
            exact offDiagPhase f hDR hlt hjD (hc (j - k) (Finset.mem_Icc.mpr (by omega)))
          · exact offDiagPhase f hDR hgt hkD (hc (k - j) (Finset.mem_Icc.mpr (by omega)))
      calc ∑ k ∈ range D,
              (∑ m ∈ Icc 1 (R + D - 1), a (m - j) * starRingEnd ℂ (a (m - k))).re
          ≤ ∑ k ∈ range D, (if k = j then (R : ℝ) else K) := Finset.sum_le_sum hterm
        _ ≤ ∑ k ∈ range D, ((if k = j then (R : ℝ) else 0) + K) := by
          refine Finset.sum_le_sum fun k _ => ?_
          split_ifs
          · exact le_add_of_nonneg_right (by positivity)
          · simp
        _ = (R : ℝ) + (D : ℝ) * K := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (range D) j, if_pos hj,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc ∑ j ∈ range D, ∑ k ∈ range D,
            (∑ m ∈ Icc 1 (R + D - 1), a (m - j) * starRingEnd ℂ (a (m - k))).re
        ≤ ∑ _j ∈ range D, ((R : ℝ) + (D : ℝ) * K) := Finset.sum_le_sum hrow
      _ = (D : ℝ) * ((R : ℝ) + (D : ℝ) * K) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = (D : ℝ) * (R : ℝ) + (D : ℝ) ^ 2 * K := by ring
  have hsum_nonneg : 0 ≤ ∑ m ∈ Icc 1 (R + D - 1), ‖∑ j ∈ range D, a (m - j)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc ((D : ℝ) * ‖S‖) ^ 2
      ≤ ((Icc 1 (R + D - 1)).card : ℝ) *
          ∑ m ∈ Icc 1 (R + D - 1), ‖∑ j ∈ range D, a (m - j)‖ ^ 2 := hcs
    _ ≤ ((R + D : ℕ) : ℝ) *
          ∑ m ∈ Icc 1 (R + D - 1), ‖∑ j ∈ range D, a (m - j)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hcard_le hsum_nonneg
    _ ≤ ((R + D : ℕ) : ℝ) * ((D : ℝ) * (R : ℝ) + (D : ℝ) ^ 2 * K) := by
        rw [hexpand]
        exact mul_le_mul_of_nonneg_left hdouble_le (by positivity)


/-- A positive correlation survives differencing with a scale independent of the interval length. -/
theorem extract_phase_derivative (f:ℕ→ℝ) {A R:ℕ} (hA:1≤A) (hAR:8*A^2≤R)
    (large:(R:ℝ)/(A:ℝ)≤‖∑ n ∈ Icc 1 R, recurPhase (f n)‖) :
    ∃ d ∈ Icc 1 (8*A^2-1), (R:ℝ)/(4*(A:ℝ)^2)≤
      ‖∑ n ∈ Icc 1 (R-d), recurPhase (f (n+d)-f n)‖ := by
  let D:ℕ:=8*A^2
  have apos:(0:ℝ)<A := by exact_mod_cast (show 0<A by omega)
  have dpos:1≤D := by
    change 0<8*A^2
    exact Nat.mul_pos (by decide) (pow_pos (show 0<A by omega) 2)
  have rpos:(0:ℝ)<R := by exact_mod_cast (show 0<R from dpos.trans hAR)
  have da:(D:ℝ)=8*(A:ℝ)^2 := by simp [D]
  by_contra hn
  push Not at hn
  have bound:=phase_van_der_corput f (K:=(R:ℝ)/(4*(A:ℝ)^2)) (by positivity) dpos hAR
    (fun d hd=>(hn d hd).le)
  have lhs:=pow_le_pow_left₀ (show 0≤(D:ℝ)*((R:ℝ)/(A:ℝ)) by positivity)
    (mul_le_mul_of_nonneg_left large (Nat.cast_nonneg D)) 2
  have lower:((D:ℝ)*((R:ℝ)/(A:ℝ)))^2=8*(D:ℝ)*(R:ℝ)^2 := by
    rw [da]
    field_simp [apos.ne']
  have mid:(D:ℝ)*(R:ℝ)+(D:ℝ)^2*((R:ℝ)/(4*(A:ℝ)^2))=3*(D:ℝ)*(R:ℝ) := by
    rw [da]
    field_simp [apos.ne']
    ring
  have dr:(D:ℝ)≤(R:ℝ) := by exact_mod_cast hAR
  have sm:((R+D:ℕ):ℝ)≤2*(R:ℝ) := by push_cast;linarith
  rw [lower] at lhs
  rw [mid] at bound
  have ub:=mul_le_mul_of_nonneg_right sm (show 0≤3*(D:ℝ)*(R:ℝ) by positivity)
  have dp:(0:ℝ)<D := by exact_mod_cast (show 0<D from dpos)
  have strict:0<(D:ℝ)*(R:ℝ)^2 := mul_pos dp (sq_pos_of_pos rpos)
  linarith only [lhs,bound,ub,strict]

end OMA.PowerRecurrence


namespace OMA.PowerRecurrence
open Finset
open scoped BigOperators

theorem positive_harmonic_of_recurrence_failure (f:ℕ→ℝ) {Q R:ℕ} (qpos:2≤Q) (rpos:1≤R)
    (haway:∀ r,1 ≤ r → r ≤ R → (Q:ℝ)⁻¹≤|f r-(round (f r):ℝ)|) :
    ∃ h : ℕ, h ∈ Icc 1 (Q^2-1) ∧ (R:ℝ)/(4*(Q^2:ℕ))≤
      ‖∑ r ∈ Icc 1 R, recurPhase ((h:ℝ)*f r)‖ := by
  set H:ℕ:=Q^2 with hHdef
  have hH_ge4:4≤H := by rw [hHdef]; nlinarith
  have hQR_pos:(0:ℝ)<Q := by exact_mod_cast (show 0<Q by omega)
  have hfejer_ub : ∀ r ∈ Icc 1 R,
      ‖∑ k ∈ range H, recurPhase ((k : ℝ) * (f r))‖ ^ 2 ≤ (H : ℝ) / 4 := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    have hdist : (Q : ℝ)⁻¹ ≤ |f r - (round (f r) : ℝ)| :=
      haway r hr.1 hr.2
    have hg := geom_phase_le (inv_pos.mpr hQR_pos) hdist H
    have hsq : ‖∑ k ∈ range H, recurPhase ((k : ℝ) * (f r))‖ ^ 2 ≤ ((2 * (Q : ℝ)⁻¹)⁻¹) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hg 2
    have hval : ((2 * (Q : ℝ)⁻¹)⁻¹) ^ 2 = (H : ℝ) / 4 := by
      rw [hHdef]
      push_cast
      field_simp [hQR_pos.ne']
      ring
    linarith
  have hsum_ub : ∑ r ∈ Icc 1 R, ‖∑ k ∈ range H, recurPhase ((k : ℝ) * (f r))‖ ^ 2 ≤
      (R : ℝ) * (H : ℝ) / 4 := by
    calc ∑ r ∈ Icc 1 R, ‖∑ k ∈ range H, recurPhase ((k : ℝ) * (f r))‖ ^ 2
        ≤ ∑ _r ∈ Icc 1 R, ((H : ℝ) / 4) := Finset.sum_le_sum hfejer_ub
      _ = (R : ℝ) * ((H : ℝ) / 4) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have : R + 1 - 1 = R := by omega
          rw [this]
      _ = (R : ℝ) * (H : ℝ) / 4 := by ring
  have hsum_id : ∑ r ∈ Icc 1 R, ‖∑ k ∈ range H, recurPhase ((k : ℝ) * (f r))‖ ^ 2 =
      (R : ℝ) * (H : ℝ) +
        2 * ∑ h ∈ Icc 1 (H - 1),
          ((H - h : ℕ) : ℝ) * (∑ r ∈ Icc 1 R, recurPhase ((h : ℝ) * f r)).re := by
    have hterm : ∀ r ∈ Icc 1 R,
        ‖∑ k ∈ range H, recurPhase ((k : ℝ) * (f r))‖ ^ 2 =
          (H : ℝ) + 2 * ∑ h ∈ Icc 1 (H - 1),
            ((H - h : ℕ) : ℝ) * (recurPhase ((h : ℝ) * f r)).re := by
      intro r _
      exact fejer_phase_expand H (f r)
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
      nsmul_eq_mul]
    have hRcard : R + 1 - 1 = R := by omega
    rw [hRcard, ← Finset.mul_sum, Finset.sum_comm]
    congr 2
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← Finset.mul_sum, Complex.re_sum]
  have hexists_h : ∃ h ∈ Icc 1 (H - 1),
      (R : ℝ) / (4 * (H : ℝ)) ≤ ‖∑ r ∈ Icc 1 R, recurPhase ((h : ℝ) * f r)‖ := by
    by_contra hsmall
    push Not at hsmall
    have hHR_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
    have hRR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
    have hneg_bound :
        - (2 * ∑ h ∈ Icc 1 (H - 1),
          ((H - h : ℕ) : ℝ) * (∑ r ∈ Icc 1 R, recurPhase ((h : ℝ) * f r)).re) ≤
        (R : ℝ) * (H : ℝ) / 2 := by
      have h1 : ∀ h ∈ Icc 1 (H - 1),
          - (((H - h : ℕ) : ℝ) * (∑ r ∈ Icc 1 R, recurPhase ((h : ℝ) * f r)).re) ≤
          (H : ℝ) * ((R : ℝ) / (4 * (H : ℝ))) := by
        intro h hh
        have hre : - (∑ r ∈ Icc 1 R, recurPhase ((h : ℝ) * f r)).re ≤
            ‖∑ r ∈ Icc 1 R, recurPhase ((h : ℝ) * f r)‖ := by
          have := Complex.re_le_norm (- ∑ r ∈ Icc 1 R, recurPhase ((h : ℝ) * f r))
          simpa using this
        have hHh : ((H - h : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.sub_le H h
        have hnorm_lt := le_of_lt (hsmall h hh)
        have hnonneg : (0 : ℝ) ≤ ((H - h : ℕ) : ℝ) := Nat.cast_nonneg _
        calc - (((H - h : ℕ) : ℝ) * (∑ r ∈ Icc 1 R, recurPhase ((h : ℝ) * f r)).re)
            = ((H - h : ℕ) : ℝ) * (- (∑ r ∈ Icc 1 R, recurPhase ((h : ℝ) * f r)).re) := by ring
          _ ≤ ((H - h : ℕ) : ℝ) * ‖∑ r ∈ Icc 1 R, recurPhase ((h : ℝ) * f r)‖ :=
              mul_le_mul_of_nonneg_left hre hnonneg
          _ ≤ (H : ℝ) * ((R : ℝ) / (4 * (H : ℝ))) :=
              mul_le_mul hHh hnorm_lt (norm_nonneg _) (le_of_lt hHR_pos)
      calc - (2 * ∑ h ∈ Icc 1 (H - 1),
              ((H - h : ℕ) : ℝ) * (∑ r ∈ Icc 1 R, recurPhase ((h : ℝ) * f r)).re)
          = 2 * ∑ h ∈ Icc 1 (H - 1),
              (- (((H - h : ℕ) : ℝ) * (∑ r ∈ Icc 1 R, recurPhase ((h : ℝ) * f r)).re)) := by
            rw [Finset.sum_neg_distrib]; ring
        _ ≤ 2 * ∑ _h ∈ Icc 1 (H - 1), ((H : ℝ) * ((R : ℝ) / (4 * (H : ℝ)))) := by
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum h1) (by norm_num)
        _ = 2 * (((H - 1 : ℕ) : ℝ) * ((H : ℝ) * ((R : ℝ) / (4 * (H : ℝ))))) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            have : H - 1 + 1 - 1 = H - 1 := by omega
            rw [this]
        _ ≤ 2 * ((H : ℝ) * ((H : ℝ) * ((R : ℝ) / (4 * (H : ℝ))))) := by
            have hH1 : ((H - 1 : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.sub_le H 1
            have hfac : 0 ≤ (H : ℝ) * ((R : ℝ) / (4 * (H : ℝ))) := by positivity
            nlinarith
        _ = (R : ℝ) * (H : ℝ) / 2 := by
            field_simp [hHR_pos.ne']
            ring
    have hRH_pos : 0 < (R : ℝ) * (H : ℝ) := mul_pos hRR_pos hHR_pos
    linarith only [hsum_ub, hsum_id, hneg_bound, hRH_pos]
  exact hexists_h

theorem norm_linear_phase_translated_Icc (t c:ℝ) (M:ℕ) :
    ‖∑ n ∈ Icc 1 M, recurPhase ((n:ℝ)*t+c)‖=
      ‖∑ n ∈ range M, recurPhase ((n:ℝ)*t)‖ := by
  have eq:∑ n ∈ Icc 1 M, recurPhase ((n:ℝ)*t+c)=
      recurPhase (t+c)*∑ n ∈ range M, recurPhase ((n:ℝ)*t) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun n _=>n-1) ?_ ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_Icc] at hn
      exact Finset.mem_range.mpr (by omega)
    · intro n hn m hm h
      rw [Finset.mem_Icc] at hn hm
      omega
    · intro i hi
      rw [Finset.mem_range] at hi
      exact ⟨i+1,Finset.mem_Icc.mpr (by omega),by omega⟩
    · intro n hn
      rw [Finset.mem_Icc] at hn
      rw [←recurPhase_add,Nat.cast_sub hn.1,Nat.cast_one]
      congr 1
      ring
  rw [eq,norm_mul,norm_recurPhase,one_mul]

end OMA.PowerRecurrence

namespace OMA.PowerRecurrence

open Finset
open scoped BigOperators

/-- The three recurrence budgets are respectively the sum of allowed
endpoint losses, the product cap for the actual shifts, and the final
denominator in the long supported exponential sum. -/
def overlapLoss : ℕ → ℕ → ℕ
  | _,0 => 0
  | A,j+1 => 8*A^2 + overlapLoss (4*A^2) j

def overlapProduct : ℕ → ℕ → ℕ
  | _,0 => 1
  | A,j+1 => 8*A^2 * overlapProduct (4*A^2) j

def overlapFinal : ℕ → ℕ → ℕ
  | A,0 => A
  | A,j+1 => overlapFinal (4*A^2) j

private theorem overlapFinal_pos (A j : ℕ) (h : 0<A) : 0<overlapFinal A j := by
  induction j generalizing A with
  | zero => exact h
  | succ j ih => exact ih _ (Nat.mul_pos (by decide) (pow_pos h 2))

/-- Natural-index forward differences, applied in the selected order. -/
def sampledDifferences : List ℕ → (ℕ → ℝ) → ℕ → ℝ
  | [],f => f
  | d::ds,f => sampledDifferences ds (fun x=>f (x+d)-f x)

private theorem many_actual_overlap_shifts (j A R : ℕ) (f : ℕ → ℝ) (hA : 0<A)
    (fits : overlapLoss A j ≤ R)
    (large : (R:ℝ)/(A:ℝ) ≤ ‖∑ t∈Icc 1 R,recurPhase (f t)‖) :
    ∃ ds : List ℕ, ds.length=j ∧ 0<ds.prod ∧ ds.prod≤overlapProduct A j ∧
      ds.sum≤overlapLoss A j ∧
      ((R-ds.sum:ℕ):ℝ)/(overlapFinal A j:ℝ) ≤
        ‖∑ t ∈ Icc 1 (R-ds.sum), recurPhase (sampledDifferences ds f t)‖ := by
  induction j generalizing A R f with
  | zero =>
      refine ⟨[],rfl,by decide,le_rfl,le_rfl,?_⟩
      simpa [sampledDifferences,overlapFinal] using large
  | succ j ih =>
      change 8*A^2+overlapLoss (4*A^2) j≤R at fits
      obtain ⟨d,hd,heavy⟩ := extract_phase_derivative f hA (by omega) large
      rw [mem_Icc] at hd
      let F : ℕ → ℝ := fun t => f (t+d)-f t
      have hC : 0<4*A^2 := Nat.mul_pos (by decide) (pow_pos hA 2)
      have smaller : ((R-d:ℕ):ℝ)/((4*A^2:ℕ):ℝ) ≤
          ‖∑ t ∈ Icc 1 (R-d),recurPhase (F t)‖ := by
        push_cast
        apply le_trans _ heavy
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast Nat.sub_le R d
      obtain ⟨ds,length,pos,prod,loss,signal⟩ := ih (4*A^2) (R-d) F hC (by omega) smaller
      refine ⟨d::ds,by simp [length],Nat.mul_pos hd.1 pos,
        Nat.mul_le_mul (by omega : d≤8*A^2) prod,?_,?_⟩
      · change d+ds.sum≤8*A^2+overlapLoss (4*A^2) j
        omega
      · have diff : R-(d+ds.sum)=R-d-ds.sum := by omega
        simpa only [List.sum_cons,diff,overlapFinal,sampledDifferences,F] using signal

private theorem sampled_is_polynomial_difference (ds : List ℕ) (f : ℝ → ℝ) (x : ℕ) :
    sampledDifferences ds (fun t=>f (t:ℝ)) x =
      OMA.PowerRecurrence.MixedDifferences.differences (ds.map (fun d=>(d:ℝ))) f (x:ℝ) := by
  induction ds generalizing f x with
  | nil => rfl
  | cons d ds ih =>
      change sampledDifferences ds (fun t=> f ((t+d:ℕ):ℝ)-f (t:ℝ)) x =
        OMA.PowerRecurrence.MixedDifferences.differences (ds.map (fun e=>(e:ℝ)))
          (OMA.PowerRecurrence.MixedDifferences.shiftDiff (d:ℝ) f) (x:ℝ)
      rw [←ih]
      apply congrArg (fun g => sampledDifferences ds g x)
      funext t
      change f ((t+d:ℕ):ℝ)-f (t:ℝ)=f ((t:ℝ)+(d:ℝ))-f (t:ℝ)
      rw [Nat.cast_add]

private theorem cast_prod_shifts (ds : List ℕ) :
    (ds.map (fun d : ℕ => (d:ℝ))).prod=((ds.prod:ℕ):ℝ) := by
  induction ds with
  | nil => simp only [List.map_nil,List.prod_nil,Nat.cast_one]
  | cons d ds ih =>
    change (d:ℝ)*(ds.map (fun x : ℕ => (x:ℝ))).prod=((d*ds.prod:ℕ):ℝ)
    rw [ih,Nat.cast_mul]

/-- All selected shifts are positive and belong to the genuine supported
overlap calculation. The resulting polynomial has the indicated single
linear frequency, including for an empty list of shifts. -/
theorem norm_sampled_power_is_linear (ds : List ℕ) (j h M : ℕ) (α : ℝ)
    (len : ds.length=j) :
    ‖∑ t∈Icc 1 M, recurPhase (sampledDifferences ds
      (fun k=>(h:ℝ)*(α*(k:ℝ)^(j+1))) t)‖ =
    ‖∑ t∈range M, recurPhase ((t:ℝ)*((((j+1).factorial*h*ds.prod:ℕ):ℝ)*α))‖ := by
  let ds' : List ℝ := ds.map (fun d : ℕ => (d:ℝ))
  let F : ℝ → ℝ := fun x=>x^(j+1)
  let c := (h:ℝ)*α*(OMA.PowerRecurrence.MixedDifferences.differences ds' F 0)
  have length : ds'.length=j := by simpa [ds'] using len
  have prod : ds'.prod=((ds.prod:ℕ):ℝ) := by
    change (ds.map (fun x : ℕ => (x:ℝ))).prod=((ds.prod:ℕ):ℝ)
    exact cast_prod_shifts ds
  have point (t : ℕ) : sampledDifferences ds (fun k => (h:ℝ)*(α*(k:ℝ)^(j+1))) t =
      (t:ℝ)*((((j+1).factorial*h*ds.prod:ℕ):ℝ)*α)+c := by
    have inter := sampled_is_polynomial_difference ds (((h:ℝ)*α) • F) t
    have f_eq : (fun k : ℕ => (h:ℝ)*(α*(k:ℝ)^(j+1))) =
        fun k : ℕ => ((((h:ℝ)*α) • F) (k:ℝ)) := by
      funext k
      change (h:ℝ)*(α*(k:ℝ)^(j+1))=((h:ℝ)*α)*(k:ℝ)^(j+1)
      ring
    rw [f_eq, inter]
    change OMA.PowerRecurrence.MixedDifferences.differences ds' (((h:ℝ)*α) • F) (t:ℝ)=_
    rw [map_smul]
    change (h:ℝ)*α*(OMA.PowerRecurrence.MixedDifferences.differences ds' F (t:ℝ))=_
    have aff := OMA.PowerRecurrence.MixedDifferences.mixed_power_affine ds' (t:ℝ)
    rw [length,prod] at aff
    change OMA.PowerRecurrence.MixedDifferences.differences ds' F (t:ℝ) =
      OMA.PowerRecurrence.MixedDifferences.differences ds' F 0 +
        ((j+1).factorial:ℝ)*(ds.prod:ℝ)*(t:ℝ) at aff
    rw [aff]
    dsimp [c]
    push_cast
    ring
  simp_rw [point]
  exact norm_linear_phase_translated_Icc _ c M


/-- A completely explicit integer horizon for one real power recurrence at degree j+1. -/
def powerRecurrenceHorizon (j Q : ℕ) : ℕ :=
  let A := 4*Q^2
  let V := (j+1).factorial*Q^2*overlapProduct A j
  2*overlapLoss A j+2*V+overlapFinal A j*V^j*Q+1

/-- A short positive recurrence for a real phase of every positive integer degree. -/
theorem power_recurrence_all_degrees (j : ℕ) (α : ℝ) (Q : ℕ) (q1 : 1≤Q) :
    ∃ (r : ℕ) (z : ℤ), 1≤r ∧ r≤powerRecurrenceHorizon j Q ∧
      |α*(r:ℝ)^(j+1)-(z:ℝ)|≤(Q:ℝ)⁻¹ := by
  rcases eq_or_lt_of_le q1 with rfl | q2
  · refine ⟨1,round α,le_rfl,?_,?_⟩
    · exact Nat.succ_pos _
    · have h := abs_sub_round α
      simp only [Nat.cast_one,one_pow,mul_one,inv_one]
      linarith
  let A := 4*Q^2
  let B := overlapFinal A j
  let V := (j+1).factorial*Q^2*overlapProduct A j
  let R := powerRecurrenceHorizon j Q
  have formula : R=2*overlapLoss A j+2*V+B*V^j*Q+1 := rfl
  have apos : 0<A := Nat.mul_pos (by decide) (pow_pos (by omega) 2)
  have bp : 0<B := overlapFinal_pos A j apos
  have rp : 1≤R := by omega
  by_contra no
  push Not at no
  obtain ⟨h,hh,signal⟩ := positive_harmonic_of_recurrence_failure
    (fun r=>α*(r:ℝ)^(j+1)) q2 rp
    (fun r lo hi => (no r (round (α*(r:ℝ)^(j+1))) lo hi).le)
  rw [mem_Icc] at hh
  have high : (R:ℝ)/(A:ℝ)≤
      ‖∑ t∈Icc 1 R,recurPhase ((h:ℝ)*(α*(t:ℝ)^(j+1)))‖ := by
    simpa [A] using signal
  obtain ⟨ds,len,prod0,prodcap,loss,final⟩ :=
    many_actual_overlap_shifts j A R _ apos (by omega) high
  let v := (j+1).factorial*h*ds.prod
  let z := round ((v:ℝ)*α)
  let δ : ℝ := |(v:ℝ)*α-(z:ℝ)|
  have vpos : 1≤v := Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) hh.1) prod0
  have vcap : v≤V := Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (by omega : h≤Q^2)) prodcap
  have shrink : (v:ℝ)^j*δ≤(Q:ℝ)⁻¹ := by
    by_cases zero : δ=0
    · rw [zero,mul_zero]
      positivity
    have nn : 0≤δ := abs_nonneg _
    have δp : 0<δ := lt_of_le_of_ne nn (Ne.symm zero)
    have br : (0:ℝ)<B := by exact_mod_cast bp
    have qr : (0:ℝ)<Q := by exact_mod_cast (show 0<Q by omega)
    have phase := norm_sampled_power_is_linear ds j h (R-ds.sum) α len
    have geom := geom_phase_le (t:=(v:ℝ)*α) δp (le_refl δ) (R-ds.sum)
    have m : ((R-ds.sum:ℕ):ℝ)/(B:ℝ) ≤ (2*δ)⁻¹ := (final.trans_eq phase).trans geom
    have half : (R:ℝ) ≤ ((R-ds.sum:ℕ):ℝ)+((R-ds.sum:ℕ):ℝ) := by
      exact_mod_cast (show R ≤ (R-ds.sum)+(R-ds.sum) by omega)
    have scaled := (div_le_div_iff₀ br (show 0<2*δ by positivity)).mp
      (show ((R-ds.sum:ℕ):ℝ)/(B:ℝ)≤1/(2*δ) by simpa only [one_div] using m)
    have bd : (R:ℝ)*δ≤(B:ℝ) := by
      have t := mul_le_mul_of_nonneg_right half nn
      nlinarith only [scaled,t]
    have req : (B:ℝ)*(V:ℝ)^j*(Q:ℝ)≤(R:ℝ) := by
      exact_mod_cast (show B*V^j*Q≤R by omega)
    have whole : (B:ℝ)*((V:ℝ)^j*δ*(Q:ℝ))≤(B:ℝ)*1 := by
      calc
        _ = ((B:ℝ)*(V:ℝ)^j*(Q:ℝ))*δ := by ring
        _ ≤ (R:ℝ)*δ := mul_le_mul_of_nonneg_right req nn
        _ ≤ _ := by simpa only [mul_one] using bd
    have vc : (v:ℝ)^j≤(V:ℝ)^j := by exact_mod_cast Nat.pow_le_pow_left vcap j
    calc
      _ ≤ (V:ℝ)^j*δ := mul_le_mul_of_nonneg_right vc nn
      _ ≤ (Q:ℝ)⁻¹ := by
        rw [←one_div]
        exact (le_div_iff₀ qr).mpr ((mul_le_mul_left br).mp whole)
  have bad := no v ((v:ℤ)^j*z) vpos ((show V≤R by omega).trans' vcap)
  have distance : |α*(v:ℝ)^(j+1)-(((v:ℤ)^j*z:ℤ):ℝ)|=(v:ℝ)^j*δ := by
    have algebra : α*(v:ℝ)^(j+1)-(((v:ℤ)^j*z:ℤ):ℝ)=(v:ℝ)^j*((v:ℝ)*α-(z:ℝ)) := by
      push_cast
      rw [pow_succ]
      ring
    rw [algebra, abs_mul, abs_of_nonneg (show 0≤(v:ℝ)^j by positivity)]
  rw [distance] at bad
  exact (not_lt_of_ge shrink) bad

end OMA.PowerRecurrence


namespace OMA.PowerRecurrence

/-- A power bound uniform in the integer approximation denominator, with
the degree fixed. -/
private def HasPowerBound (f : ℕ → ℕ) : Prop := ∃ e : ℕ, ∀ Q : ℕ, 2≤Q → f Q≤Q^e

private theorem bound_const (c : ℕ) : HasPowerBound (fun _=>c) := by
  exact ⟨c,fun Q h => (show c<2^c from Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left h c)⟩

private theorem bound_id : HasPowerBound (fun Q=>Q) := ⟨1,fun Q _ => by simp⟩

private theorem bound_mul {f g : ℕ → ℕ} (hf : HasPowerBound f) (hg : HasPowerBound g) :
    HasPowerBound (fun Q=>f Q*g Q) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a+b,fun Q h=>?_⟩
  rw [pow_add]
  exact Nat.mul_le_mul (ha Q h) (hb Q h)

private theorem bound_add {f g : ℕ → ℕ} (hf : HasPowerBound f) (hg : HasPowerBound g) :
    HasPowerBound (fun Q=>f Q+g Q) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨max a b+1,fun Q h=>?_⟩
  have pos : 0<Q := by omega
  have first := (ha Q h).trans (Nat.pow_le_pow_right pos (le_max_left a b))
  have second := (hb Q h).trans (Nat.pow_le_pow_right pos (le_max_right a b))
  calc
    _ ≤ Q^(max a b)+Q^(max a b) := Nat.add_le_add first second
    _ = Q^(max a b)*2 := (Nat.mul_two _).symm
    _ ≤ Q^(max a b)*Q := Nat.mul_le_mul_left _ h
    _ = _ := (pow_succ _ _).symm

private theorem bound_pow {f : ℕ → ℕ} (hf : HasPowerBound f) (k : ℕ) :
    HasPowerBound (fun Q=>(f Q)^k) := by
  obtain ⟨a,ha⟩ := hf
  refine ⟨a*k,fun Q h=>?_⟩
  rw [pow_mul]
  exact Nat.pow_le_pow_left (ha Q h) k

private theorem all_overlap_budgets_polynomial (j : ℕ) (f : ℕ → ℕ) (hf : HasPowerBound f) :
    HasPowerBound (fun Q=>overlapLoss (f Q) j) ∧
    HasPowerBound (fun Q=>overlapProduct (f Q) j) ∧
    HasPowerBound (fun Q=>overlapFinal (f Q) j) := by
  induction j generalizing f with
  | zero => exact ⟨bound_const 0,bound_const 1,hf⟩
  | succ j ih =>
      have sq := bound_pow hf 2
      have scale := bound_mul (bound_const 4) sq
      have cap := bound_mul (bound_const 8) sq
      obtain ⟨loss,prod,final⟩ := ih _ scale
      exact ⟨bound_add cap loss,bound_mul cap prod,final⟩

theorem all_degree_horizon_polynomial (j : ℕ) :
    ∃ C : ℕ, ∀ Q : ℕ, 2≤Q → powerRecurrenceHorizon j Q≤Q^C := by
  have qs := bound_pow bound_id 2
  have start := bound_mul (bound_const 4) qs
  obtain ⟨loss,prod,final⟩ := all_overlap_budgets_polynomial j _ start
  have v := bound_mul (bound_mul (bound_const (j+1).factorial) qs) prod
  have scale := bound_mul (bound_mul final (bound_pow v j)) bound_id
  exact bound_add (bound_add (bound_add (bound_mul (bound_const 2) loss)
    (bound_mul (bound_const 2) v)) scale) (bound_const 1)

/-- Every real coefficient returns close to an integer along a positive
power on a scale polynomial in the accuracy denominator, uniformly in the
coefficient and denominator. -/
theorem all_degree_polynomial_recurrence (j : ℕ) :
    ∃ C : ℕ, ∀ (α:ℝ) (Q:ℕ), 1≤Q → ∃ (r:ℕ) (z:ℤ),
      1≤r ∧ r≤Q^C ∧ |α*(r:ℝ)^(j+1)-(z:ℝ)|≤(Q:ℝ)⁻¹ := by
  obtain ⟨C,hC⟩ := all_degree_horizon_polynomial j
  refine ⟨C,fun α Q q1=>?_⟩
  rcases eq_or_lt_of_le q1 with rfl|q2
  · refine ⟨1,round α,le_rfl,by simp,?_⟩
    have h := abs_sub_round α
    simp only [Nat.cast_one,one_pow,mul_one,inv_one]
    linarith
  · obtain ⟨r,z,positive,bound,accurate⟩ := power_recurrence_all_degrees j α Q q2.le
    exact ⟨r,z,positive,bound.trans (hC Q q2),accurate⟩

end OMA.PowerRecurrence


namespace OMA.PowerRecurrence

/-- The dependency on degree in the monomial recurrence suffices for the
ordinary-interval phase-partition budget. -/
private theorem bounded_sum {Q a b X Y : ℕ} (q : 2≤Q) (hx : X≤Q^a) (hy : Y≤Q^b) :
    X+Y≤Q^(a+b+1) := by
  have qp : 0<Q := by omega
  have x := hx.trans (Nat.pow_le_pow_right qp (show a≤a+b by omega))
  have y := hy.trans (Nat.pow_le_pow_right qp (show b≤a+b by omega))
  calc
    X+Y ≤ Q^(a+b)+Q^(a+b) := Nat.add_le_add x y
    _ = Q^(a+b)*2 := (Nat.mul_two _).symm
    _ ≤ Q^(a+b)*Q := Nat.mul_le_mul_left _ q
    _ = _ := (pow_succ _ _).symm

private theorem overlap_sized (j Q : ℕ) (q : 2≤Q) (A e : ℕ) (a : A≤Q^e) :
    overlapLoss A j ≤ Q^((e+4)*8^j) ∧
    overlapProduct A j ≤ Q^((e+4)*8^j) ∧
    overlapFinal A j ≤ Q^((e+4)*8^j) := by
  have qp : 0<Q := by omega
  induction j generalizing A e with
  | zero =>
    refine ⟨Nat.zero_le _,Nat.one_le_pow _ _ qp,?_⟩
    exact a.trans (Nat.pow_le_pow_right qp (by omega : e≤(e+4)*8^0))
  | succ j ih =>
    have sq : A^2≤Q^(e*2) := by rw [pow_mul]; exact Nat.pow_le_pow_left a 2
    have four : 4≤Q^2 := by simpa using (Nat.pow_le_pow_left q 2)
    have eight : 8≤Q^3 := by simpa using (Nat.pow_le_pow_left q 3)
    have next : 4*A^2≤Q^(e*2+2) := by
      rw [pow_add,mul_comm (Q^(e*2))]
      exact Nat.mul_le_mul four sq
    have cap : 8*A^2≤Q^(e*2+3) := by
      rw [pow_add,mul_comm (Q^(e*2))]
      exact Nat.mul_le_mul eight sq
    obtain ⟨loss,prod,final⟩ := ih _ _ next
    have large : e*2+3+(e*2+2+4)*8^j+1≤(e+4)*8^(j+1) := by
      rw [pow_succ]
      have pos : 1≤(8:ℕ)^j := Nat.one_le_pow _ _ (by decide)
      nlinarith only [pos,Nat.mul_le_mul_left e pos]
    have mono {c : ℕ} (hc : c≤e*2+3+(e*2+2+4)*8^j+1) :
        Q^c≤Q^((e+4)*8^(j+1)) := Nat.pow_le_pow_right qp (hc.trans large)
    refine ⟨(bounded_sum q cap loss).trans (mono (le_refl _)),?_,final.trans (mono (by omega))⟩
    change 8*A^2*overlapProduct (4*A^2) j≤_
    calc
      _ ≤ Q^(e*2+3)*Q^((e*2+2+4)*8^j) := Nat.mul_le_mul cap prod
      _ = Q^(e*2+3+(e*2+2+4)*8^j) := (pow_add _ _ _).symm
      _ ≤ _ := mono (by omega)

private theorem factorial_sized (j Q : ℕ) (q : 2≤Q) :
    (j+1).factorial≤Q^(8^(j+1)) := by
  have qp : 0<Q := by omega
  induction j with
  | zero => exact Nat.one_le_pow _ _ qp
  | succ j ih =>
    have h : j+1<8^(j+1) := Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_left (by decide : 2≤8) (j+1))
    have base : j+2≤Q^(8^(j+1)) := by
      have h' : 8^(j+1)<2^(8^(j+1)) := Nat.lt_two_pow_self
      exact (show j+2≤8^(j+1) by omega).trans
        (h'.le.trans (Nat.pow_le_pow_left q _))
    rw [Nat.factorial_succ]
    calc
      _ ≤ Q^(8^(j+1))*Q^(8^(j+1)) := Nat.mul_le_mul base ih
      _ = Q^(8^(j+1)+8^(j+1)) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right qp (by rw [pow_succ 8 (j+1)]; omega)

theorem explicit_all_degree_horizon (j Q : ℕ) (q : 2≤Q) :
    powerRecurrenceHorizon j Q≤Q^(2^(6*j+8)) := by
  let A := 4*Q^2
  let D := 8^(j+1)
  let V := (j+1).factorial*Q^2*overlapProduct A j
  let C := (3*j+4)*D+1
  have qp : 0<Q := by omega
  have d : 8≤D := by
    dsimp [D]
    exact Nat.le_self_pow (by omega) _
  have f : 4≤Q^2 := by simpa using (Nat.pow_le_pow_left q 2)
  have a : A≤Q^4 := by
    change 4*Q^2≤Q^(2+2)
    rw [pow_add]
    exact Nat.mul_le_mul_right _ f
  obtain ⟨loss,prod,final⟩ := overlap_sized j Q q A 4 a
  have eqd : (4+4)*8^j=D := by dsimp [D]; rw [pow_succ]; omega
  rw [eqd] at loss prod final
  have v : V≤Q^(3*D) := by
    have raw := Nat.mul_le_mul
      (Nat.mul_le_mul_right (Q^2) (factorial_sized j Q q)) prod
    change V≤_ at raw
    rw [←pow_add,←pow_add] at raw
    exact raw.trans (Nat.pow_le_pow_right qp (by omega))
  have double {X a : ℕ} (hx : X≤Q^a) : 2*X≤Q^(a+1) := by
    rw [pow_succ,mul_comm (Q^a)]
    exact Nat.mul_le_mul q hx
  have jd : 0≤j*D := Nat.zero_le _
  have l : 2*overlapLoss A j≤Q^C := (double loss).trans
    (Nat.pow_le_pow_right qp (by dsimp [C]; nlinarith))
  have v' : 2*V≤Q^C := (double v).trans
    (Nat.pow_le_pow_right qp (by dsimp [C]; nlinarith))
  have w : overlapFinal A j*V^j*Q≤Q^C := by
    have pv := Nat.pow_le_pow_left v j
    rw [←pow_mul] at pv
    have h := Nat.mul_le_mul_right Q (Nat.mul_le_mul final pv)
    rw [←pow_add,←pow_succ] at h
    exact h.trans (Nat.pow_le_pow_right qp (by dsimp [C]; nlinarith))
  have one : 1≤Q^C := Nat.one_le_pow _ _ qp
  have jsmall : j+4≤D := by
    have h : j<8^j := Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_left (by decide : 2≤8) j)
    dsimp [D]
    rw [pow_succ]
    omega
  have expbound : C+2≤4*D^2 := by
    have mult := Nat.mul_le_mul_right D jsmall
    dsimp [C]
    nlinarith only [mult,d]
  have closed : 4*D^2=2^(6*j+8) := by
    change 2^2*((2^3)^(j+1))^2=2^(6*j+8)
    rw [←pow_mul,←pow_mul,←pow_add]
    congr 1
    omega
  have q4 : 4*Q^C≤Q^(C+2) := by
    rw [pow_add Q C 2,mul_comm (Q^C)]
    exact Nat.mul_le_mul_right _ f
  change 2*overlapLoss A j+2*V+overlapFinal A j*V^j*Q+1≤_
  calc
    _ ≤ 4*Q^C := by omega
    _ ≤ Q^(C+2) := q4
    _ ≤ _ := Nat.pow_le_pow_right qp (expbound.trans_eq closed)

/-- A uniform polynomial-in-accuracy return with singly exponential
degree dependence in its exponent. -/
theorem real_monomial_return (j : ℕ) (α : ℝ) (Q : ℕ) (q : 1≤Q) :
    ∃ (r : ℕ) (z : ℤ), 1≤r ∧ r≤Q^(2^(6*j+8)) ∧
      |α*(r:ℝ)^(j+1)-(z:ℝ)|≤(Q:ℝ)⁻¹ := by
  rcases eq_or_lt_of_le q with rfl|hq
  · refine ⟨1,round α,le_rfl,by simp,?_⟩
    have h := abs_sub_round α
    simp only [Nat.cast_one,one_pow,mul_one,inv_one]
    linarith
  obtain ⟨r,z,pos,hi,dist⟩ := power_recurrence_all_degrees j α Q hq.le
  exact ⟨r,z,pos,hi.trans (explicit_all_degree_horizon j Q hq),dist⟩

theorem phase_budget_power_recurrence (j : ℕ) (α : ℝ) (Q : ℕ) (q : 1≤Q) :
    ∃ (r : ℕ) (z : ℤ), 1≤r ∧ r≤Q^(2^(2^(j+1+2))) ∧
      |α*(r:ℝ)^(j+1)-(z:ℝ)|≤(Q:ℝ)⁻¹ := by
  rcases eq_or_lt_of_le q with rfl|hq
  · refine ⟨1,round α,le_rfl,by simp,?_⟩
    have h := abs_sub_round α
    simp only [Nat.cast_one,one_pow,mul_one,inv_one]
    linarith
  obtain ⟨r,z,pos,hi,distance⟩ := power_recurrence_all_degrees j α Q hq.le
  have exponent (i : ℕ) : 6*i+8≤2^(i+1+2) := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [show i+1+1+2=(i+1+2)+1 by omega,pow_succ (2:ℕ) (i+1+2)]
      omega
  exact ⟨r,z,pos,hi.trans ((explicit_all_degree_horizon j Q hq).trans
    (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by decide) (exponent j)))),distance⟩

end OMA.PowerRecurrence
