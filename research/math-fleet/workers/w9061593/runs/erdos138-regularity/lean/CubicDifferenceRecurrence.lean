/- The underlying sum expansions follow the stock quadratic verifier. The correlation bound here accepts arbitrary phases and shifts. -/
import Mathlib

namespace E138Regularity.Higher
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
      simp only [a,if_pos first,if_pos second,mul_conj_e]
      rw [rep]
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

end E138Regularity.Higher
