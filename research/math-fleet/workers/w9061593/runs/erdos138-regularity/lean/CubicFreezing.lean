import Mathlib

/-!
Degree-two phase freezing from the canonical Erdős 138 phase partition
(merged PR #124769). This keeps the original Dirichlet and Heilbronn
arguments and specializes the induction to roots of degree at most two.
The cubic inverse only supplies quadratic phases, so higher-degree
recurrence is unnecessary for this step.
-/


open Finset
open scoped BigOperators Classical

namespace E138Regularity.CubicFreezing

/- ### Partitions into progressions

`Pt N Q` says that `{0, ..., N-1}` is partitioned into progressions `b + j r` (`j < M`) whose
cells satisfy `Q b r M`. Reduction files may declare no definitions besides the hypotheses, so
the predicate is a parameter, pinned down by `hPt`. -/

section Partitions

variable {Pt : ℕ → (ℕ → ℕ → ℕ → Prop) → Prop}
  (hPt : ∀ N Q, Pt N Q ↔
    ∃ (ι : Type) (_ : Fintype ι) (b r M : ι → ℕ),
      (∀ s, 1 ≤ r s ∧ 1 ≤ M s ∧ Q (b s) (r s) (M s)) ∧
      (∀ s j, j < M s → b s + j * r s < N) ∧
      (∀ i, i < N → ∃ s j, j < M s ∧ b s + j * r s = i) ∧
      (∀ s s' j j', j < M s → j' < M s' → b s + j * r s = b s' + j' * r s' → s = s' ∧ j = j'))
include hPt

theorem part_mono {N : ℕ} {Q Q' : ℕ → ℕ → ℕ → Prop} (h : ∀ b r M, Q b r M → Q' b r M)
    (hP : Pt N Q) : Pt N Q' := by
  obtain ⟨ι, hι, b, r, M, h1, h2, h3, h4⟩ := (hPt _ _).1 hP
  exact (hPt _ _).2 ⟨ι, hι, b, r, M, fun s => ⟨(h1 s).1, (h1 s).2.1, h _ _ _ (h1 s).2.2⟩, h2, h3, h4⟩

theorem part_single {N : ℕ} {Q : ℕ → ℕ → ℕ → Prop} (hN : 1 ≤ N) (hQ : Q 0 1 N) :
    Pt N Q := by
  refine (hPt _ _).2 ⟨Unit, inferInstance, fun _ => 0, fun _ => 1, fun _ => N,
    fun _ => ⟨le_rfl, hN, hQ⟩, ?_, ?_, ?_⟩
  · intro _ j hj
    simpa using hj
  · intro i hi
    exact ⟨(), i, hi, by simp⟩
  · intro s s' j j' _ _ h
    exact ⟨Subsingleton.elim _ _, by simpa using h⟩

theorem part_comp {N : ℕ} {Q : ℕ → ℕ → ℕ → Prop}
    (hP : Pt N (fun b r M => Pt M (fun b' r' M' => Q (b + b' * r) (r' * r) M'))) :
    Pt N Q := by
  obtain ⟨ι, hι, b, r, M, h1, h2, h3, h4⟩ := (hPt _ _).1 hP
  choose κ hκ b' r' M' h1' h2' h3' h4' using fun s => (hPt _ _).1 (h1 s).2.2
  refine (hPt _ _).2 ⟨Σ s, κ s, inferInstance, fun p => b p.1 + b' p.1 p.2 * r p.1,
    fun p => r' p.1 p.2 * r p.1, fun p => M' p.1 p.2, ?_, ?_, ?_, ?_⟩
  · rintro ⟨s, t⟩
    exact ⟨Nat.mul_pos (h1' s t).1 (h1 s).1, (h1' s t).2.1, (h1' s t).2.2⟩
  · rintro ⟨s, t⟩ j hj
    have hin := h2' s t j hj
    have hout := h2 s _ hin
    calc b s + b' s t * r s + j * (r' s t * r s) = b s + (b' s t + j * r' s t) * r s := by ring
      _ < N := hout
  · intro i hi
    obtain ⟨s, j₀, hj₀, hs⟩ := h3 i hi
    obtain ⟨t, j, hj, ht⟩ := h3' s j₀ hj₀
    refine ⟨⟨s, t⟩, j, hj, ?_⟩
    calc b s + b' s t * r s + j * (r' s t * r s) = b s + (b' s t + j * r' s t) * r s := by ring
      _ = i := by rw [ht, hs]
  · rintro ⟨s, t⟩ ⟨s', t'⟩ j j' hj hj' heq
    have e1 : b s + (b' s t + j * r' s t) * r s = b s' + (b' s' t' + j' * r' s' t') * r s' := by
      calc b s + (b' s t + j * r' s t) * r s = b s + b' s t * r s + j * (r' s t * r s) := by ring
        _ = b s' + b' s' t' * r s' + j' * (r' s' t' * r s') := heq
        _ = b s' + (b' s' t' + j' * r' s' t') * r s' := by ring
    obtain ⟨rfl, hi⟩ := h4 s s' _ _ (h2' s t j hj) (h2' s' t' j' hj') e1
    obtain ⟨rfl, rfl⟩ := h4' s t t' j j' hj hj' hi
    exact ⟨rfl, rfl⟩

omit hPt in
private lemma lt_ceil_div {j A r : ℕ} (hr : 1 ≤ r) : j < (A + r - 1) / r ↔ j * r < A := by
  rw [← Nat.add_one_le_iff, Nat.le_div_iff_mul_le (by omega), Nat.add_mul, one_mul]
  generalize j * r = u
  omega

theorem part_residues {N r : ℕ} {Q : ℕ → ℕ → ℕ → Prop} (hr : 1 ≤ r) (hrN : r ≤ N)
    (hQ : ∀ c, c < r → Q c r ((N - c + r - 1) / r)) : Pt N Q := by
  refine (hPt _ _).2 ⟨Fin r, inferInstance, fun c => c.1, fun _ => r, fun c => (N - c.1 + r - 1) / r,
    ?_, ?_, ?_, ?_⟩
  · intro c
    refine ⟨hr, ?_, hQ c.1 c.2⟩
    have hc := c.2
    rw [Nat.le_div_iff_mul_le (by omega)]
    omega
  · intro c j hj
    dsimp only at hj ⊢
    have hc := c.2
    have h := (lt_ceil_div hr).1 hj
    generalize j * r = u at h ⊢
    omega
  · intro i hi
    refine ⟨⟨i % r, Nat.mod_lt _ (by omega)⟩, i / r, ?_, Nat.mod_add_div' i r⟩
    show i / r < (N - i % r + r - 1) / r
    rw [lt_ceil_div hr]
    have h := Nat.mod_add_div' i r
    generalize i / r * r = u at h ⊢
    omega
  · intro c c' j j' _ _ h
    have hc := c.2
    have hc' := c'.2
    have hmod : c.1 = c'.1 := by
      have e1 : (c.1 + j * r) % r = c.1 := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
      have e2 : (c'.1 + j' * r) % r = c'.1 := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc']
      have h' : c.1 + j * r = c'.1 + j' * r := h
      rw [← e1, ← e2, h']
    refine ⟨Fin.ext hmod, ?_⟩
    have h' : c.1 + j * r = c'.1 + j' * r := h
    rw [hmod] at h'
    exact Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_left_cancel h')

theorem part_chunks {N W : ℕ} {Q : ℕ → ℕ → ℕ → Prop} (hW : 1 ≤ W) (hWN : W ≤ N)
    (hQ : ∀ b M, W ≤ M → M < 2 * W → Q b 1 M) : Pt N Q := by
  set k := N / W with hk
  have hk1 : 1 ≤ k := by rw [hk, Nat.le_div_iff_mul_le (by omega)]; omega
  have hdm := Nat.div_add_mod N W
  have hmlt := Nat.mod_lt N (show W > 0 by omega)
  rw [← hk] at hdm
  have hkW : (k - 1) * W + W = W * k := by
    have h1 : k - 1 + 1 = k := by omega
    calc (k - 1) * W + W = (k - 1 + 1) * W := by ring
      _ = W * k := by rw [h1, mul_comm]
  let Mq : Fin k → ℕ := fun q => if q.1 + 1 = k then N - q.1 * W else W
  have hM_last : ∀ q : Fin k, q.1 + 1 = k → Mq q = N - q.1 * W := fun q h => if_pos h
  have hM_mid : ∀ q : Fin k, q.1 + 1 ≠ k → Mq q = W := fun q h => if_neg h
  have hlast_eq : ∀ q : Fin k, q.1 + 1 = k → q.1 * W = (k - 1) * W := fun q h => by
    rw [show q.1 = k - 1 by omega]
  have hmid_le : ∀ q : Fin k, q.1 + 1 ≠ k → q.1 * W + W ≤ N := fun q h => by
    have hq := q.2
    have h1 : (q.1 + 1) * W ≤ k * W := Nat.mul_le_mul_right W (by omega)
    rw [Nat.add_mul, one_mul] at h1
    rw [mul_comm k W] at h1
    omega
  refine (hPt _ _).2 ⟨Fin k, inferInstance, fun q => q.1 * W, fun _ => 1, Mq, ?_, ?_, ?_, ?_⟩
  · intro q
    refine ⟨le_rfl, ?_, hQ _ _ ?_ ?_⟩
    · by_cases h : q.1 + 1 = k
      · rw [hM_last q h, hlast_eq q h]; omega
      · rw [hM_mid q h]; exact hW
    · by_cases h : q.1 + 1 = k
      · rw [hM_last q h, hlast_eq q h]; omega
      · rw [hM_mid q h]
    · by_cases h : q.1 + 1 = k
      · rw [hM_last q h, hlast_eq q h]; omega
      · rw [hM_mid q h]; omega
  · intro q j hj
    simp only [mul_one]
    by_cases h : q.1 + 1 = k
    · rw [hM_last q h] at hj
      have := hlast_eq q h
      omega
    · rw [hM_mid q h] at hj
      have := hmid_le q h
      omega
  · intro i hi
    by_cases hik : i / W + 1 < k
    · refine ⟨⟨i / W, by omega⟩, i % W, ?_, ?_⟩
      · rw [hM_mid _ (by simp only; omega)]
        exact Nat.mod_lt _ (by omega)
      · simp only [mul_one]
        have := Nat.div_add_mod i W
        rw [mul_comm] at this
        omega
    · refine ⟨⟨k - 1, by omega⟩, i - (k - 1) * W, ?_, ?_⟩
      · rw [hM_last _ (by simp only; omega)]
        simp only
        have h1 : (k - 1) * W ≤ i := by
          have h2 : (k - 1) * W ≤ (i / W) * W := Nat.mul_le_mul_right W (by omega)
          have h3 := Nat.div_mul_le_self i W
          omega
        omega
      · simp only [mul_one]
        have h1 : (k - 1) * W ≤ i := by
          have h2 : (k - 1) * W ≤ (i / W) * W := Nat.mul_le_mul_right W (by omega)
          have h3 := Nat.div_mul_le_self i W
          omega
        omega
  · have key : ∀ q q' : Fin k, ∀ j j', j < Mq q → q.1 < q'.1 → q.1 * W + j ≠ q'.1 * W + j' := by
      intro q q' j j' hj hlt
      have hq' := q'.2
      rw [hM_mid q (by omega)] at hj
      have h1 : (q.1 + 1) * W ≤ q'.1 * W := Nat.mul_le_mul_right W (by omega)
      rw [Nat.add_mul, one_mul] at h1
      omega
    intro q q' j j' hj hj' h
    simp only [mul_one] at h
    rcases lt_trichotomy q.1 q'.1 with hlt | heq | hgt
    · exact absurd h (key q q' j j' hj hlt)
    · have hqq : q = q' := Fin.ext heq
      subst hqq
      exact ⟨rfl, by omega⟩
    · exact absurd h.symm (key q' q j' j hj' hgt)

theorem part_toFin {N : ℕ} {Q : ℕ → ℕ → ℕ → Prop} (hP : Pt N Q) :
    ∃ (m : ℕ) (b r M : Fin m → ℕ), (∀ s, 1 ≤ r s ∧ 1 ≤ M s ∧ Q (b s) (r s) (M s)) ∧
      (∀ s, ∀ j ∈ range (M s), b s + j * r s ∈ range N) ∧
      (∀ i ∈ range N, ∃! p : Σ s : Fin m, range (M s), b p.1 + p.2.1 * r p.1 = i) := by
  obtain ⟨ι, hι, b, r, M, h1, h2, h3, h4⟩ := (hPt _ _).1 hP
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, fun q => b (e q), fun q => r (e q), fun q => M (e q), fun q => h1 _,
    fun q j hj => mem_range.2 (h2 _ j (mem_range.1 hj)), ?_⟩
  intro i hi
  obtain ⟨s, j, hj, hji⟩ := h3 i (mem_range.1 hi)
  have hs : e (e.symm s) = s := e.apply_symm_apply s
  refine ⟨⟨e.symm s, ⟨j, mem_range.2 (by show j < M (e (e.symm s)); rw [hs]; exact hj)⟩⟩, by simp only [hs]; exact hji, ?_⟩
  rintro ⟨q, ⟨j', hj'⟩⟩ hq
  have hq' : b (e q) + j' * r (e q) = b s + j * r s := hq.trans hji.symm
  obtain ⟨h5, h6⟩ := h4 _ _ _ _ (mem_range.1 hj') hj hq'
  have hqs : q = e.symm s := by rw [← h5]; simp
  subst hqs
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
  exact Subtype.ext h6


theorem part_mono' {N : ℕ} {Q Q' : ℕ → ℕ → ℕ → Prop}
    (h : ∀ b r M, (∀ j, j < M → b + j * r < N) → Q b r M → Q' b r M)
    (hP : Pt N Q) : Pt N Q' := by
  obtain ⟨ι, hι, b, r, M, h1, h2, h3, h4⟩ := (hPt _ _).1 hP
  exact (hPt _ _).2 ⟨ι, hι, b, r, M, fun s => ⟨(h1 s).1, (h1 s).2.1, h _ _ _ (h2 s) (h1 s).2.2⟩, h2, h3, h4⟩

end Partitions

/- ### Phases -/

section Phases

variable {ph : ℝ → ℂ} (hph : ∀ x : ℝ, ph x = Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)))
include hph

theorem norm_ph (x : ℝ) : ‖ph x‖ = 1 := by
  rw [hph]
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem ph_add_int (x : ℝ) (n : ℤ) : ph (x + n) = ph x := by
  rw [hph, hph]
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((x + n : ℝ) : ℂ) =
      2 * Real.pi * Complex.I * (x : ℂ) + n * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem norm_ph_add_sub (x y : ℝ) : ‖ph (x + y) - ph x‖ ≤ 2 * Real.pi * |y| := by
  have h1 : ph (x + y) - ph x = ph x * (Complex.exp (Complex.I * ((2 * Real.pi * y : ℝ) : ℂ)) - 1) := by
    rw [hph, hph]
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h1, norm_mul, norm_ph hph, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]

end Phases

/- ### Polynomials along progressions -/

open Polynomial in
theorem coeff_comp_linear {p : ℝ[X]} {D : ℕ} (hD : 1 ≤ D) (hp : p.natDegree ≤ D) (s a : ℝ) :
    (p.comp (C s * X + C a)).coeff D = p.coeff D * s ^ D := by
  rcases lt_or_eq_of_le hp with hlt | heq
  · have h1 : (p.comp (C s * X + C a)).natDegree < D :=
      lt_of_le_of_lt (natDegree_comp_le.trans
        ((Nat.mul_le_mul_left _ natDegree_linear_le).trans (le_of_eq (mul_one _)))) hlt
    rw [coeff_eq_zero_of_natDegree_lt h1, coeff_eq_zero_of_natDegree_lt hlt, zero_mul]
  · by_cases hs : s = 0
    · subst hs
      have : (p.comp (C 0 * X + C a)) = C (p.eval a) := by
        rw [C_0, zero_mul, zero_add, comp_C]
      rw [this, coeff_C, if_neg (by omega), zero_pow (by omega), mul_zero]
    · have h := coeff_comp_degree_mul_degree (p := p) (q := C s * X + C a)
        (by rw [natDegree_linear hs]; omega)
      rw [natDegree_linear hs, mul_one, leadingCoeff_linear hs, heq] at h
      rw [h, leadingCoeff, heq]

/- ### The induction on the degree -/

open Polynomial

section Freezing

variable {Pt : ℕ → (ℕ → ℕ → ℕ → Prop) → Prop}
  (hPt : ∀ N Q, Pt N Q ↔
    ∃ (ι : Type) (_ : Fintype ι) (b r M : ι → ℕ),
      (∀ s, 1 ≤ r s ∧ 1 ≤ M s ∧ Q (b s) (r s) (M s)) ∧
      (∀ s j, j < M s → b s + j * r s < N) ∧
      (∀ i, i < N → ∃ s j, j < M s ∧ b s + j * r s = i) ∧
      (∀ s s' j j', j < M s → j' < M s' → b s + j * r s = b s' + j' * r s' → s = s' ∧ j = j'))
  {ph : ℝ → ℂ} (hph : ∀ x : ℝ, ph x = Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)))
  {cx : ℕ → ℝ} (hcx : ∀ d : ℕ, cx d = ((2 : ℝ) ^ (2 ^ (d + 4)))⁻¹)
include hPt hph hcx

theorem freeze_zero (p : ℝ[X]) (hp : p.natDegree ≤ 0) (ε : ℝ) (hε : 0 < ε) (N : ℕ)
    (hN : 2 / ε ≤ (N : ℝ) ^ cx 0) : Pt N (fun b r M => ((N : ℝ) ^ cx 0) ≤ (M : ℝ) ∧ ∃ θ : ℂ, ‖θ‖ = 1 ∧ ∀ j, j < M → ‖ph (p.eval ((b + j * r : ℕ) : ℝ)) - θ‖ ≤ ε) := by
  have hcxp : 0 < cx 0 := by rw [hcx]; positivity
  have hcx1 : cx 0 ≤ 1 := by
    rw [hcx]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hN1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h
      rw [Nat.cast_zero, Real.zero_rpow hcxp.ne'] at hN
      have : 0 < 2 / ε := by positivity
      linarith
    · exact h
  refine part_single hPt hN1 ⟨?_, ph (p.coeff 0), norm_ph hph _, fun j _ => ?_⟩
  · have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    calc (N : ℝ) ^ cx 0 ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 hcx1
      _ = N := Real.rpow_one _
  · rw [eq_C_of_natDegree_le_zero hp]
    simp [hε.le]

theorem freeze_succ (d : ℕ) (hRec : ∀ α : ℝ, ∀ Q : ℕ, 1 ≤ Q → ∃ (r : ℕ) (n : ℤ), 1 ≤ r ∧ r ≤ Q ^ (2 ^ (2 ^ (d + 1 + 2))) ∧ |α * (r : ℝ) ^ (d + 1) - n| ≤ (Q : ℝ)⁻¹)
    (ih : ∀ p : ℝ[X], p.natDegree ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ N : ℕ,
      2 / ε ≤ (N : ℝ) ^ cx d → Pt N (fun b r M => ((N : ℝ) ^ cx d) ≤ (M : ℝ) ∧ ∃ θ : ℂ, ‖θ‖ = 1 ∧ ∀ j, j < M → ‖ph (p.eval ((b + j * r : ℕ) : ℝ)) - θ‖ ≤ ε))
    (p : ℝ[X]) (hp : p.natDegree ≤ d + 1) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (N : ℕ)
    (hN : 2 / ε ≤ (N : ℝ) ^ cx (d + 1)) : Pt N (fun b r M => ((N : ℝ) ^ cx (d + 1)) ≤ (M : ℝ) ∧ ∃ θ : ℂ, ‖θ‖ = 1 ∧ ∀ j, j < M → ‖ph (p.eval ((b + j * r : ℕ) : ℝ)) - θ‖ ≤ ε) := by
  -- exponents
  obtain ⟨A, hA⟩ : ∃ A, A = 2 ^ (d + 2) := ⟨_, rfl⟩
  have hx : d < 2 ^ d := Nat.lt_two_pow_self
  have hA' : A = 2 ^ d * 4 := by rw [hA, pow_add]; norm_num
  have hdA : 4 * (d + 1) ≤ A := by omega
  have h8 : 2 ^ (d + 1 + 4) = 8 * A := by
    rw [hA, show d + 1 + 4 = (d + 2) + 3 by omega, pow_add]; ring
  have h4 : 2 ^ (d + 4) = 4 * A := by
    rw [hA, show d + 4 = (d + 2) + 2 by omega, pow_add]; ring
  have h2 : 2 ^ (d + 1 + 2) = 2 * A := by
    rw [hA, show d + 1 + 2 = (d + 2) + 1 by omega, pow_add]; ring
  obtain ⟨K, hK⟩ : ∃ K, K = 2 ^ (8 * A) := ⟨_, rfl⟩
  obtain ⟨Kh, hKhd⟩ : ∃ Kh, Kh = 2 ^ (8 * A - 1) := ⟨_, rfl⟩
  obtain ⟨K', hK'⟩ : ∃ K', K' = 2 ^ (4 * A) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = 2 ^ (2 * A) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ (6 * A - 1) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = 2 ^ (4 * A + 2) := ⟨_, rfl⟩
  have hKh : K = Kh * 2 := by
    rw [hK, hKhd, ← pow_succ]; congr 1; omega
  have hPE : P * E = Kh := by
    rw [hP, hE, hKhd, ← pow_add]; congr 1; omega
  have hGK' : G = K' * 4 := by
    rw [hG, hK', pow_add]; norm_num
  have hGKh : G ≤ Kh := by
    rw [hG, hKhd]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hGP : G * (d + 1) + (d + 1) + 5 ≤ P := by
    have h1 : 2 * (d + 1) + 5 ≤ 2 ^ (2 * A - 3) := by
      have h2' : 2 ^ (d + 4) ≤ 2 ^ (2 * A - 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 2 ^ (d + 4) = 2 ^ d * 16 := by rw [pow_add]; norm_num
      omega
    have h2' : G * 2 ^ (2 * A - 3) = P := by
      rw [hG, hP, ← pow_add]; congr 1; omega
    have hG1 : 1 ≤ G := by rw [hG]; exact Nat.one_le_two_pow
    have h3 := Nat.mul_le_mul_right (d + 6) hG1
    have h4' : G * (2 * (d + 1) + 5) = G * (d + 1) + G * (d + 6) := by ring
    have h5 := Nat.mul_le_mul_left G h1
    omega
  have hcxD : cx (d + 1) = ((K : ℕ) : ℝ)⁻¹ := by
    rw [hcx, h8, hK]; push_cast; rfl
  have hcxd : cx d = ((K' : ℕ) : ℝ)⁻¹ := by
    rw [hcx, h4, hK']; push_cast; rfl
  have hKpos : K ≠ 0 := by rw [hK]; positivity
  have hK'pos : K' ≠ 0 := by rw [hK']; positivity
  -- the scale `T`
  set τ := (N : ℝ) ^ cx (d + 1) with hτ
  have h2ε : 2 ≤ 2 / ε := by rw [le_div_iff₀ hε]; linarith
  have hτ2 : 2 ≤ τ := h2ε.trans hN
  obtain ⟨T, hT⟩ : ∃ T, T = ⌊τ⌋₊ := ⟨_, rfl⟩
  have hT2 : 2 ≤ T := by
    rw [hT]; exact Nat.le_floor (by exact_mod_cast hτ2)
  have hTτ : (T : ℝ) ≤ τ := by rw [hT]; exact Nat.floor_le (by linarith)
  have hτT : τ < T + 1 := by rw [hT]; exact Nat.lt_floor_add_one τ
  have hTR : (2 : ℝ) ≤ T := by exact_mod_cast hT2
  have hεT : 1 < ε * T := by
    have h1 : 2 / ε < T + 1 := lt_of_le_of_lt hN hτT
    rw [div_lt_iff₀ hε] at h1
    nlinarith
  have hTK : T ^ K ≤ N := by
    have h1 : (T : ℝ) ^ K ≤ τ ^ K := pow_le_pow_left₀ (by positivity) hTτ K
    have h2' : τ ^ K = N := by
      rw [hτ, hcxD]; exact Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hKpos
    exact_mod_cast h1.trans h2'.le
  -- the recurrence for the top coefficient
  obtain ⟨r, n, hr1, hrQ, he⟩ :=
    hRec (p.coeff (d + 1)) (T ^ P) (Nat.one_le_pow _ _ (by omega))
  have hrKh : r ≤ T ^ Kh := by
    rw [h2, ← hE, ← pow_mul, hPE] at hrQ; exact hrQ
  set e : ℝ := p.coeff (d + 1) * (r : ℝ) ^ (d + 1) - n with he_def
  have he' : |e| ≤ ((T : ℝ) ^ P)⁻¹ := by
    have := he; push_cast at this; exact this
  have hrN : r ≤ N :=
    hrKh.trans ((Nat.pow_le_pow_right (by omega) (by omega : Kh ≤ K)).trans hTK)
  obtain ⟨W, hW⟩ : ∃ W, W = T ^ G := ⟨_, rfl⟩
  have hW1 : 1 ≤ W := by rw [hW]; exact Nat.one_le_pow _ _ (by omega)
  have hWℓ : ∀ c, c < r → W ≤ (N - c + r - 1) / r := by
    intro c hc
    rw [Nat.le_div_iff_mul_le (by omega), hW]
    have h1 : T ^ G * r ≤ T ^ Kh * T ^ Kh :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hGKh) hrKh
    have h2' : T ^ Kh * T ^ Kh = T ^ K := by rw [← pow_add, hKh, mul_two]
    omega
  -- the perturbation bound
  have hstar : 2 * Real.pi * (2 * (T : ℝ) ^ G) ^ (d + 1) * (2 * T) ≤ (T : ℝ) ^ P := by
    have hpi := Real.pi_le_four
    have h16 : (16 : ℝ) ≤ (T : ℝ) ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hTR 4
      norm_num at this; linarith
    have h2d : (2 : ℝ) ^ (d + 1) ≤ (T : ℝ) ^ (d + 1) := pow_le_pow_left₀ (by norm_num) hTR _
    have hX : 0 ≤ (T : ℝ) ^ (G * (d + 1)) * T := by positivity
    calc 2 * Real.pi * (2 * (T : ℝ) ^ G) ^ (d + 1) * (2 * T)
        = (4 * Real.pi) * (2 : ℝ) ^ (d + 1) * ((T : ℝ) ^ (G * (d + 1)) * T) := by ring
      _ ≤ 16 * (T : ℝ) ^ (d + 1) * ((T : ℝ) ^ (G * (d + 1)) * T) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (by linarith) h2d (by positivity) (by norm_num)) hX
      _ ≤ (T : ℝ) ^ 4 * (T : ℝ) ^ (d + 1) * ((T : ℝ) ^ (G * (d + 1)) * T) := by gcongr
      _ = (T : ℝ) ^ (G * (d + 1) + (d + 1) + 5) := by ring
      _ ≤ (T : ℝ) ^ P := pow_le_pow_right₀ (by linarith) hGP
  -- residue classes, then chunks
  refine part_comp hPt ?_
  refine part_residues hPt hr1 hrN (fun c hc => ?_)
  refine part_comp hPt ?_
  refine part_chunks hPt hW1 (hWℓ c hc) (fun j0 W' hW' hW'2 => ?_)
  -- the polynomial on one chunk, with the near-integer top coefficient removed
  obtain ⟨p1, hp1d⟩ : ∃ q : ℝ[X],
      q = p.comp (C (r : ℝ) * X + C (c : ℝ)) - C (n : ℝ) * X ^ (d + 1) := ⟨_, rfl⟩
  obtain ⟨p2, hp2d⟩ : ∃ q : ℝ[X], q = p1.comp (C 1 * X + C (j0 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨p3, hp3d⟩ : ∃ q : ℝ[X], q = p2 - C e * X ^ (d + 1) := ⟨_, rfl⟩
  have hdeg_comp : ∀ (q : ℝ[X]) (a s : ℝ), q.natDegree ≤ d + 1 →
      (q.comp (C s * X + C a)).natDegree ≤ d + 1 := fun q a s hq =>
    natDegree_comp_le.trans ((Nat.mul_le_mul hq natDegree_linear_le).trans (le_of_eq (mul_one _)))
  have hdeg_mon : ∀ a : ℝ, (C a * X ^ (d + 1)).natDegree ≤ d + 1 := fun a =>
    natDegree_C_mul_X_pow_le a (d + 1)
  have hp1 : p1.natDegree ≤ d + 1 := by
    rw [hp1d]; exact (natDegree_sub_le _ _).trans (max_le (hdeg_comp p _ _ hp) (hdeg_mon _))
  have hp1c : p1.coeff (d + 1) = e := by
    rw [hp1d, coeff_sub, coeff_comp_linear (by omega) hp, coeff_C_mul_X_pow, if_pos rfl, he_def]
  have hp2 : p2.natDegree ≤ d + 1 := by rw [hp2d]; exact hdeg_comp p1 _ _ hp1
  have hp2c : p2.coeff (d + 1) = e := by
    rw [hp2d, coeff_comp_linear (by omega) hp1, hp1c, one_pow, mul_one]
  have hp3 : p3.natDegree ≤ d := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [hp3d, coeff_sub, coeff_C_mul_X_pow]
    rcases Nat.lt_or_ge (d + 1) k with hk' | hk'
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp2 hk'), if_neg (by omega), sub_zero]
    · have hk1 : k = d + 1 := by omega
      rw [hk1, if_pos rfl, hp2c, sub_self]
  have hev : ∀ w : ℝ, p.eval ((r : ℝ) * (1 * w + j0) + c) =
      p3.eval w + e * w ^ (d + 1) + n * (1 * w + j0) ^ (d + 1) := by
    intro w
    rw [hp3d, hp2d, hp1d]
    simp only [eval_sub, eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_pow]
    ring
  -- the inner freezing partition
  have hWge : (T : ℝ) ^ 4 ≤ (W' : ℝ) ^ cx d := by
    have h1 : ((T ^ G : ℕ) : ℝ) ≤ W' := by exact_mod_cast (hW ▸ hW')
    calc (T : ℝ) ^ 4 = (((T : ℝ) ^ 4) ^ K') ^ (((K' : ℕ) : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (by positivity) hK'pos).symm
      _ = ((T ^ G : ℕ) : ℝ) ^ cx d := by
          rw [hcxd, hGK', ← pow_mul, mul_comm 4 K']; push_cast; rfl
      _ ≤ (W' : ℝ) ^ cx d := Real.rpow_le_rpow (by positivity) h1 (by rw [hcxd]; positivity)
  have h4T : (4 : ℝ) * T ≤ (T : ℝ) ^ 4 := by
    have h8' : (8 : ℝ) ≤ (T : ℝ) ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hTR 3
      norm_num at this; linarith
    nlinarith
  have hthr : 2 / (ε / 2) ≤ (W' : ℝ) ^ cx d := by
    have h1 : 2 / (ε / 2) ≤ 4 * T := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < ε / 2)]; nlinarith
    linarith
  have inner := ih p3 hp3 (ε / 2) (by positivity) (by linarith) W' hthr
  refine part_mono' hPt (fun b'' r'' M'' hmem hcell => ?_) inner
  obtain ⟨hlen, θ, hθ, hcl⟩ := hcell
  refine ⟨?_, θ, hθ, fun j hj => ?_⟩
  · have hT1 : (T : ℝ) + 1 ≤ (T : ℝ) ^ 4 := by linarith
    linarith
  · have hw := hmem j hj
    have hpt : (((c + (j0 + b'' * 1) * r + j * (r'' * 1 * r)) : ℕ) : ℝ) =
        (r : ℝ) * (1 * ((b'' + j * r'' : ℕ) : ℝ) + j0) + c := by push_cast; ring
    rw [hpt, hev]
    have hz : (n : ℝ) * (1 * ((b'' + j * r'' : ℕ) : ℝ) + j0) ^ (d + 1) =
        (((n * (((b'' + j * r'' + j0 : ℕ) : ℤ)) ^ (d + 1)) : ℤ) : ℝ) := by push_cast; ring
    rw [hz, ph_add_int hph]
    have hw2 : ((b'' + j * r'' : ℕ) : ℝ) ≤ 2 * (T : ℝ) ^ G := by
      have : b'' + j * r'' ≤ 2 * T ^ G := by rw [← hW]; omega
      exact_mod_cast this
    have hpert : 2 * Real.pi * |e * ((b'' + j * r'' : ℕ) : ℝ) ^ (d + 1)| ≤ ε / 2 := by
      have hY : 0 ≤ 2 * Real.pi * (2 * (T : ℝ) ^ G) ^ (d + 1) := by positivity
      have hTP : 0 < (T : ℝ) ^ P := by positivity
      calc 2 * Real.pi * |e * ((b'' + j * r'' : ℕ) : ℝ) ^ (d + 1)|
          = 2 * Real.pi * (|e| * ((b'' + j * r'' : ℕ) : ℝ) ^ (d + 1)) := by
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((b'' + j * r'' : ℕ) : ℝ) ^ (d + 1))]
        _ ≤ 2 * Real.pi * (((T : ℝ) ^ P)⁻¹ * (2 * (T : ℝ) ^ G) ^ (d + 1)) := by
            gcongr
        _ = (2 * Real.pi * (2 * (T : ℝ) ^ G) ^ (d + 1)) / (T : ℝ) ^ P := by
            rw [div_eq_mul_inv]; ring
        _ ≤ ε / 2 := by
            rw [div_le_iff₀ hTP]
            have h1 := mul_le_mul_of_nonneg_left hstar (by linarith : (0 : ℝ) ≤ ε / 2)
            calc 2 * Real.pi * (2 * (T : ℝ) ^ G) ^ (d + 1)
                ≤ (ε * T) * (2 * Real.pi * (2 * (T : ℝ) ^ G) ^ (d + 1)) :=
                  le_mul_of_one_le_left hY hεT.le
              _ = ε / 2 * (2 * Real.pi * (2 * (T : ℝ) ^ G) ^ (d + 1) * (2 * T)) := by ring
              _ ≤ ε / 2 * (T : ℝ) ^ P := h1
    calc ‖ph (eval ((b'' + j * r'' : ℕ) : ℝ) p3 + e * ((b'' + j * r'' : ℕ) : ℝ) ^ (d + 1)) - θ‖
        ≤ ‖ph (eval ((b'' + j * r'' : ℕ) : ℝ) p3 + e * ((b'' + j * r'' : ℕ) : ℝ) ^ (d + 1)) -
            ph (eval ((b'' + j * r'' : ℕ) : ℝ) p3)‖ +
          ‖ph (eval ((b'' + j * r'' : ℕ) : ℝ) p3) - θ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * Real.pi * |e * ((b'' + j * r'' : ℕ) : ℝ) ^ (d + 1)| + ε / 2 :=
          add_le_add (norm_ph_add_sub hph _ _) (hcl j hj)
      _ ≤ ε := by linarith


end Freezing

def SquareRec : Prop :=
  ∀ α : ℝ, ∀ Q : ℕ, 1 ≤ Q →
    ∃ (r : ℕ) (n : ℤ), 1 ≤ r ∧ r ≤ Q ^ (2 ^ (2 ^ 4)) ∧ |α * (r : ℝ) ^ 2 - n| ≤ (Q : ℝ)⁻¹

end E138Regularity.CubicFreezing

section Child1


/-
# Polynomial recurrence for squares (Heilbronn's theorem with polynomial bound)

We prove `E138Regularity.CubicFreezing.SquareRec`:
for every real `α` and every integer `Q ≥ 1`, there exist `1 ≤ r ≤ Q ^ (2 ^ (2 ^ 4))`
and `n : ℤ` such that `|α * r ^ 2 - n| ≤ Q⁻¹`.

For `Q = 1`, `r = 1` and `n = round α` suffice immediately.
For `Q ≥ 2`, we use a self-contained Fejér kernel and van der Corput differencing argument:
1. If `|α * r ^ 2 - round (α * r ^ 2)| > Q⁻¹` for every `r ∈ {1, ..., R}`, then evaluating
   the Fejér kernel of order `H = Q ^ 2` at `α * r ^ 2` forces a harmonic `1 ≤ h < H` with
   `‖∑ r ∈ Icc 1 R, e (h * α * r ^ 2)‖ ≥ R / (4 * H)`.
2. Applying Cauchy–Schwarz (van der Corput differencing) with shift `D = 64 * H ^ 2` and
   `R = 2 * H * D ^ 2 * Q = 8192 * Q ^ 11 ≤ Q ^ 24 ≤ Q ^ (2 ^ 16)` yields a shift `1 ≤ d < D`
   whose linear geometric sum exceeds `H * D * Q`, whence `|(2 * h * d * α) - round (2 * h * d * α)| ≤ (2 * H * D * Q)⁻¹`.
3. Setting `r = 2 * h * d ≤ 2 * H * D ≤ Q ^ 13 ≤ Q ^ (2 ^ 16)` and `n = r * round (r * α)`
   gives `|α * r ^ 2 - n| ≤ r * (2 * H * D * Q)⁻¹ ≤ Q⁻¹`.
-/

namespace Erdos138SquaresRecurrence

open Finset
open scoped BigOperators

/-- Unimodular complex exponential `e(x) = exp(2π i x)`. -/
private noncomputable def e (x : ℝ) : ℂ :=
  Complex.exp (↑(2 * Real.pi * x) * Complex.I)

private lemma norm_e (x : ℝ) : ‖e x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

private lemma e_zero : e 0 = 1 := by
  simp [e]

private lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  rw [e, e, e, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma e_nat_mul (n : ℕ) (x : ℝ) : e ((n : ℝ) * x) = (e x) ^ n := by
  rw [e, e, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma e_int (m : ℤ) : e (m : ℝ) = 1 := by
  rw [e]
  have h : (↑(2 * Real.pi * (m : ℝ)) * Complex.I : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I m

private lemma e_sub_int (x : ℝ) (m : ℤ) : e (x - (m : ℝ)) = e x := by
  have h : e x = e (x - (m : ℝ)) * e (m : ℝ) := by
    rw [← e_add]
    congr 1
    ring
  rw [h, e_int, mul_one]

private lemma conj_e (x : ℝ) : starRingEnd ℂ (e x) = e (-x) := by
  rw [e, e, ← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private lemma mul_conj_e (x y : ℝ) : e x * starRingEnd ℂ (e y) = e (x - y) := by
  rw [conj_e, ← e_add, sub_eq_add_neg]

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

/-- Lower bound `4 * |t - round t| ≤ ‖e t - 1‖`. -/
private lemma four_mul_dist_le_norm_e_sub_one (t : ℝ) :
    4 * |t - (round t : ℝ)| ≤ ‖e t - 1‖ := by
  set u : ℝ := t - (round t : ℝ) with hu_def
  have heu : e t = e u := (e_sub_int t (round t)).symm
  rw [heu]
  have hsq : ‖e u - 1‖ ^ 2 = 4 * Real.sin (Real.pi * u) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero,
      e, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have h1 : Real.sin (2 * Real.pi * u) ^ 2 + Real.cos (2 * Real.pi * u) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq (2 * Real.pi * u)
    have h2 : Real.cos (2 * Real.pi * u) = 2 * Real.cos (Real.pi * u) ^ 2 - 1 := by
      have := Real.cos_two_mul (Real.pi * u)
      simpa [mul_assoc] using this
    have h3 : Real.sin (Real.pi * u) ^ 2 + Real.cos (Real.pi * u) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq (Real.pi * u)
    nlinarith
  have hnorm_eq : ‖e u - 1‖ = 2 * |Real.sin (Real.pi * u)| := by
    have h1 : ‖e u - 1‖ ^ 2 = (2 * |Real.sin (Real.pi * u)|) ^ 2 := by
      rw [hsq, mul_pow, sq_abs]
      ring
    have h2 : 0 ≤ ‖e u - 1‖ := norm_nonneg _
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
private lemma norm_geom_sum_e_le {t δ : ℝ} (hδ : 0 < δ) (hdist : δ ≤ |t - (round t : ℝ)|)
    (N : ℕ) :
    ‖∑ k ∈ range N, e ((k : ℝ) * t)‖ ≤ (2 * δ)⁻¹ := by
  have hsum : ∑ k ∈ range N, e ((k : ℝ) * t) = ∑ k ∈ range N, (e t) ^ k := by
    refine Finset.sum_congr rfl fun k _ => e_nat_mul k t
  rw [hsum]
  have h4δ : 4 * δ ≤ ‖e t - 1‖ :=
    le_trans (by linarith) (four_mul_dist_le_norm_e_sub_one t)
  have hne : e t ≠ 1 := by
    intro heq
    rw [heq, sub_self, norm_zero] at h4δ
    linarith
  rw [geom_sum_eq hne, norm_div]
  have hnum : ‖(e t) ^ N - 1‖ ≤ 2 := by
    calc ‖(e t) ^ N - 1‖ ≤ ‖(e t) ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖e t‖ ^ N + 1 := by rw [norm_pow, norm_one]
      _ = 2 := by rw [norm_e, one_pow]; norm_num
  have hdiv : ‖(e t) ^ N - 1‖ / ‖e t - 1‖ ≤ 2 / (4 * δ) := by
    calc ‖(e t) ^ N - 1‖ / ‖e t - 1‖ ≤ 2 / ‖e t - 1‖ :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ 2 / (4 * δ) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) h4δ
  have h24 : (2 : ℝ) / (4 * δ) = (2 * δ)⁻¹ := by
    field_simp [hδ.ne']
    ring
  linarith

/-- Expansion of the unnormalized Fejér kernel `‖∑_{k < H} e(k t)‖ ^ 2`. -/
private lemma fejer_expand (H : ℕ) (t : ℝ) :
    ‖∑ k ∈ range H, e ((k : ℝ) * t)‖ ^ 2 =
      (H : ℝ) + 2 * ∑ h ∈ Icc 1 (H - 1), ((H - h : ℕ) : ℝ) * (e ((h : ℝ) * t)).re := by
  induction H with
  | zero =>
    simp
  | succ H ih =>
    rw [Finset.sum_range_succ, norm_add_sq_complex, ih, norm_e, one_pow]
    have hcross : (e ((H : ℝ) * t) * starRingEnd ℂ (∑ k ∈ range H, e ((k : ℝ) * t))).re =
        ∑ h ∈ Icc 1 H, (e ((h : ℝ) * t)).re := by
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
      have hsum_add : ∑ h ∈ Icc 1 H, (((H + 1 + 1 - h : ℕ) : ℝ) * (e ((h : ℝ) * t)).re) =
          (∑ h ∈ Icc 1 H, ((H + 1 - h : ℕ) : ℝ) * (e ((h : ℝ) * t)).re) +
          ∑ h ∈ Icc 1 H, (e ((h : ℝ) * t)).re := by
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

/-- Off-diagonal correlation bound in van der Corput differencing. -/
private lemma off_diag_bound {α δ : ℝ} {h D R j k : ℕ}
    (hδ : 0 < δ) (hDR : D ≤ R) (hjk : j < k) (hkD : k < D)
    (hdist : δ ≤ |(2 * (h : ℝ) * ((k - j : ℕ) : ℝ) * α) -
      (round (2 * (h : ℝ) * ((k - j : ℕ) : ℝ) * α) : ℝ)|) :
    let a : ℕ → ℂ := fun r => if 1 ≤ r ∧ r ≤ R then e ((h : ℝ) * α * (r : ℝ) ^ 2) else 0
    (∑ m ∈ Icc 1 (R + D - 1), a (m - j) * starRingEnd ℂ (a (m - k))).re ≤ (2 * δ)⁻¹ := by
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
  set t : ℝ := 2 * (h : ℝ) * (d : ℝ) * α with ht_def
  set c : ℂ := e ((h : ℝ) * α * ((d : ℝ) ^ 2 + 2 * (d : ℝ))) with hc_def
  have hgeom : ∑ m ∈ Icc (k + 1) (j + R), a (m - j) * starRingEnd ℂ (a (m - k)) =
      c * ∑ i ∈ range (R - d), e ((i : ℝ) * t) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun m _ => m - (k + 1)) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_Icc] at hm
      rw [Finset.mem_range]
      omega
    · intro m₁ hm₁ m₂ hm₂ heq
      rw [Finset.mem_Icc] at hm₁ hm₂
      omega
    · intro i hi
      rw [Finset.mem_range] at hi
      refine ⟨k + 1 + i, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro m hm
      rw [Finset.mem_Icc] at hm
      have hmj_cond : 1 ≤ m - j ∧ m - j ≤ R := by omega
      have hmk_cond : 1 ≤ m - k ∧ m - k ≤ R := by omega
      simp only [a, if_pos hmj_cond, if_pos hmk_cond]
      rw [mul_conj_e, hc_def, ← e_add]
      congr 1
      have hmk_eq : ((m - k : ℕ) : ℝ) = ((m - (k + 1) : ℕ) : ℝ) + 1 := by
        have : m - k = (m - (k + 1)) + 1 := by omega
        rw [this, Nat.cast_add, Nat.cast_one]
      have hmj_eq : ((m - j : ℕ) : ℝ) = ((m - (k + 1) : ℕ) : ℝ) + 1 + (d : ℝ) := by
        have : m - j = (m - (k + 1)) + 1 + d := by omega
        rw [this]
        push_cast
        ring
      rw [hmj_eq, hmk_eq, ht_def]
      ring
  rw [hgeom]
  calc (c * ∑ i ∈ range (R - d), e ((i : ℝ) * t)).re
      ≤ ‖c * ∑ i ∈ range (R - d), e ((i : ℝ) * t)‖ := Complex.re_le_norm _
    _ = ‖c‖ * ‖∑ i ∈ range (R - d), e ((i : ℝ) * t)‖ := norm_mul _ _
    _ = ‖∑ i ∈ range (R - d), e ((i : ℝ) * t)‖ := by rw [hc_def, norm_e, one_mul]
    _ ≤ (2 * δ)⁻¹ := norm_geom_sum_e_le hδ hdist (R - d)

/-- Diagonal correlation identity in van der Corput differencing. -/
private lemma diag_eq {α : ℝ} {h D R j : ℕ} (hjD : j < D) :
    let a : ℕ → ℂ := fun r => if 1 ≤ r ∧ r ≤ R then e ((h : ℝ) * α * (r : ℝ) ^ 2) else 0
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
private lemma shifted_sum_eq {α : ℝ} {h D R j : ℕ} (hjD : j < D) :
    let a : ℕ → ℂ := fun r => if 1 ≤ r ∧ r ≤ R then e ((h : ℝ) * α * (r : ℝ) ^ 2) else 0
    ∑ m ∈ Icc 1 (R + D - 1), a (m - j) = ∑ r ∈ Icc 1 R, e ((h : ℝ) * α * (r : ℝ) ^ 2) := by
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

/-- Cauchy–Schwarz for a real sum over a finite set. -/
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

/-- Van der Corput inequality for the quadratic exponential sum. -/
private lemma van_der_corput_bound {α δ : ℝ} {h D R : ℕ}
    (hδ : 0 < δ) (hD : 1 ≤ D) (hDR : D ≤ R)
    (hdist : ∀ d ∈ Icc 1 (D - 1),
      δ ≤ |(2 * (h : ℝ) * (d : ℝ) * α) - (round (2 * (h : ℝ) * (d : ℝ) * α) : ℝ)|) :
    ((D : ℝ) * ‖∑ r ∈ Icc 1 R, e ((h : ℝ) * α * (r : ℝ) ^ 2)‖) ^ 2 ≤
      ((R + D : ℕ) : ℝ) * ((D : ℝ) * (R : ℝ) + (D : ℝ) ^ 2 * (2 * δ)⁻¹) := by
  set S : ℂ := ∑ r ∈ Icc 1 R, e ((h : ℝ) * α * (r : ℝ) ^ 2) with hS_def
  set a : ℕ → ℂ := fun r => if 1 ≤ r ∧ r ≤ R then e ((h : ℝ) * α * (r : ℝ) ^ 2) else 0
  have hDS : (D : ℂ) * S = ∑ m ∈ Icc 1 (R + D - 1), ∑ j ∈ range D, a (m - j) := by
    rw [Finset.sum_comm]
    have hterm : ∀ j ∈ range D, ∑ m ∈ Icc 1 (R + D - 1), a (m - j) = S :=
      fun j hj => shifted_sum_eq (Finset.mem_range.mp hj)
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
      (D : ℝ) * (R : ℝ) + (D : ℝ) ^ 2 * (2 * δ)⁻¹ := by
    have hrow : ∀ j ∈ range D,
        ∑ k ∈ range D,
          (∑ m ∈ Icc 1 (R + D - 1), a (m - j) * starRingEnd ℂ (a (m - k))).re ≤
        (R : ℝ) + (D : ℝ) * (2 * δ)⁻¹ := by
      intro j hj
      have hjD : j < D := Finset.mem_range.mp hj
      have hterm : ∀ k ∈ range D,
          (∑ m ∈ Icc 1 (R + D - 1), a (m - j) * starRingEnd ℂ (a (m - k))).re ≤
            if k = j then (R : ℝ) else (2 * δ)⁻¹ := by
        intro k hk
        have hkD : k < D := Finset.mem_range.mp hk
        by_cases hkj : k = j
        · subst hkj
          rw [if_pos rfl]
          exact le_of_eq (diag_eq hjD)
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
            exact off_diag_bound hδ hDR hlt hjD (hdist (j - k) (Finset.mem_Icc.mpr (by omega)))
          · exact off_diag_bound hδ hDR hgt hkD (hdist (k - j) (Finset.mem_Icc.mpr (by omega)))
      calc ∑ k ∈ range D,
              (∑ m ∈ Icc 1 (R + D - 1), a (m - j) * starRingEnd ℂ (a (m - k))).re
          ≤ ∑ k ∈ range D, (if k = j then (R : ℝ) else (2 * δ)⁻¹) := Finset.sum_le_sum hterm
        _ ≤ ∑ k ∈ range D, ((if k = j then (R : ℝ) else 0) + (2 * δ)⁻¹) := by
          refine Finset.sum_le_sum fun k _ => ?_
          split_ifs
          · exact le_add_of_nonneg_right (by positivity)
          · simp
        _ = (R : ℝ) + (D : ℝ) * (2 * δ)⁻¹ := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (range D) j, if_pos hj,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc ∑ j ∈ range D, ∑ k ∈ range D,
            (∑ m ∈ Icc 1 (R + D - 1), a (m - j) * starRingEnd ℂ (a (m - k))).re
        ≤ ∑ _j ∈ range D, ((R : ℝ) + (D : ℝ) * (2 * δ)⁻¹) := Finset.sum_le_sum hrow
      _ = (D : ℝ) * ((R : ℝ) + (D : ℝ) * (2 * δ)⁻¹) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = (D : ℝ) * (R : ℝ) + (D : ℝ) ^ 2 * (2 * δ)⁻¹ := by ring
  have hsum_nonneg : 0 ≤ ∑ m ∈ Icc 1 (R + D - 1), ‖∑ j ∈ range D, a (m - j)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc ((D : ℝ) * ‖S‖) ^ 2
      ≤ ((Icc 1 (R + D - 1)).card : ℝ) *
          ∑ m ∈ Icc 1 (R + D - 1), ‖∑ j ∈ range D, a (m - j)‖ ^ 2 := hcs
    _ ≤ ((R + D : ℕ) : ℝ) *
          ∑ m ∈ Icc 1 (R + D - 1), ‖∑ j ∈ range D, a (m - j)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hcard_le hsum_nonneg
    _ ≤ ((R + D : ℕ) : ℝ) * ((D : ℝ) * (R : ℝ) + (D : ℝ) ^ 2 * (2 * δ)⁻¹) := by
        rw [hexpand]
        exact mul_le_mul_of_nonneg_left hdouble_le (by positivity)

end Erdos138SquaresRecurrence

open Finset Erdos138SquaresRecurrence
open scoped BigOperators

theorem E138Regularity.CubicFreezing.quadratic_recurrence : E138Regularity.CubicFreezing.SquareRec := by
  intro α Q hQ
  rcases eq_or_lt_of_le hQ with rfl | hQ2
  · refine ⟨1, round α, le_rfl, by norm_num, ?_⟩
    have h := abs_sub_round α
    simp only [Nat.cast_one, one_pow, mul_one, inv_one]
    linarith
  have hQ_ge2 : 2 ≤ Q := hQ2
  have hQR_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  set H : ℕ := Q ^ 2 with hH_def
  set D : ℕ := 64 * H ^ 2 with hD_def
  set R : ℕ := 2 * H * D ^ 2 * Q with hR_def
  have hH_ge4 : 4 ≤ H := by
    rw [hH_def]
    nlinarith
  have hD_ge1 : 1 ≤ D := by
    rw [hD_def]
    nlinarith
  have hDR : D ≤ R := by
    rw [hR_def]
    have h1 : 1 ≤ 2 * H * D * Q :=
      Nat.mul_pos (Nat.mul_pos (by omega : 0 < 2 * H) hD_ge1) (by omega : 0 < Q)
    calc D = D * 1 := (mul_one D).symm
      _ ≤ D * (2 * H * D * Q) := Nat.mul_le_mul_left D h1
      _ = 2 * H * D ^ 2 * Q := by ring
  have hR_le : R ≤ Q ^ (2 ^ (2 ^ 4)) := by
    have hR_eq : R = 8192 * Q ^ 11 := by
      rw [hR_def, hD_def, hH_def]
      ring
    have h8192 : 8192 ≤ Q ^ 13 := by
      calc 8192 = 2 ^ 13 := by norm_num
        _ ≤ Q ^ 13 := Nat.pow_le_pow_left hQ_ge2 13
    have h24 : 24 ≤ 2 ^ (2 ^ 4) := by norm_num
    calc R = 8192 * Q ^ 11 := hR_eq
      _ ≤ Q ^ 13 * Q ^ 11 := Nat.mul_le_mul_right _ h8192
      _ = Q ^ 24 := by rw [← pow_add]
      _ ≤ Q ^ (2 ^ (2 ^ 4)) := Nat.pow_le_pow_right (by omega) h24
  have h2HD_le : 2 * H * D ≤ Q ^ (2 ^ (2 ^ 4)) := by
    have hDQ : 1 ≤ D * Q := by nlinarith only [hD_ge1, hQ_ge2]
    calc 2 * H * D = (2 * H * D) * 1 := (mul_one _).symm
      _ ≤ (2 * H * D) * (D * Q) := Nat.mul_le_mul_left _ hDQ
      _ = R := by rw [hR_def]; ring
      _ ≤ Q ^ (2 ^ (2 ^ 4)) := hR_le
  by_contra hnone
  push Not at hnone
  -- Step 1: Fejér kernel upper bound gives a large harmonic `h ∈ Icc 1 (H - 1)`
  have hfejer_ub : ∀ r ∈ Icc 1 R,
      ‖∑ k ∈ range H, e ((k : ℝ) * (α * (r : ℝ) ^ 2))‖ ^ 2 ≤ (H : ℝ) / 4 := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    have hdist : (Q : ℝ)⁻¹ ≤ |α * (r : ℝ) ^ 2 - (round (α * (r : ℝ) ^ 2) : ℝ)| :=
      le_of_lt (hnone r (round (α * (r : ℝ) ^ 2)) hr.1 (le_trans hr.2 hR_le))
    have hg := norm_geom_sum_e_le (inv_pos.mpr hQR_pos) hdist H
    have hsq : ‖∑ k ∈ range H, e ((k : ℝ) * (α * (r : ℝ) ^ 2))‖ ^ 2 ≤ ((2 * (Q : ℝ)⁻¹)⁻¹) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hg 2
    have hval : ((2 * (Q : ℝ)⁻¹)⁻¹) ^ 2 = (H : ℝ) / 4 := by
      rw [hH_def]
      push_cast
      field_simp [hQR_pos.ne']
      ring
    linarith
  have hsum_ub : ∑ r ∈ Icc 1 R, ‖∑ k ∈ range H, e ((k : ℝ) * (α * (r : ℝ) ^ 2))‖ ^ 2 ≤
      (R : ℝ) * (H : ℝ) / 4 := by
    calc ∑ r ∈ Icc 1 R, ‖∑ k ∈ range H, e ((k : ℝ) * (α * (r : ℝ) ^ 2))‖ ^ 2
        ≤ ∑ _r ∈ Icc 1 R, ((H : ℝ) / 4) := Finset.sum_le_sum hfejer_ub
      _ = (R : ℝ) * ((H : ℝ) / 4) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have : R + 1 - 1 = R := by omega
          rw [this]
      _ = (R : ℝ) * (H : ℝ) / 4 := by ring
  have hsum_id : ∑ r ∈ Icc 1 R, ‖∑ k ∈ range H, e ((k : ℝ) * (α * (r : ℝ) ^ 2))‖ ^ 2 =
      (R : ℝ) * (H : ℝ) +
        2 * ∑ h ∈ Icc 1 (H - 1),
          ((H - h : ℕ) : ℝ) * (∑ r ∈ Icc 1 R, e ((h : ℝ) * α * (r : ℝ) ^ 2)).re := by
    have hterm : ∀ r ∈ Icc 1 R,
        ‖∑ k ∈ range H, e ((k : ℝ) * (α * (r : ℝ) ^ 2))‖ ^ 2 =
          (H : ℝ) + 2 * ∑ h ∈ Icc 1 (H - 1),
            ((H - h : ℕ) : ℝ) * (e ((h : ℝ) * α * (r : ℝ) ^ 2)).re := by
      intro r _
      rw [fejer_expand]
      congr 2
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [mul_assoc]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
      nsmul_eq_mul]
    have hRcard : R + 1 - 1 = R := by omega
    rw [hRcard, ← Finset.mul_sum, Finset.sum_comm]
    congr 2
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← Finset.mul_sum, Complex.re_sum]
  have hexists_h : ∃ h ∈ Icc 1 (H - 1),
      (R : ℝ) / (4 * (H : ℝ)) ≤ ‖∑ r ∈ Icc 1 R, e ((h : ℝ) * α * (r : ℝ) ^ 2)‖ := by
    by_contra hsmall
    push Not at hsmall
    have hHR_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
    have hRR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
    have hneg_bound :
        - (2 * ∑ h ∈ Icc 1 (H - 1),
          ((H - h : ℕ) : ℝ) * (∑ r ∈ Icc 1 R, e ((h : ℝ) * α * (r : ℝ) ^ 2)).re) ≤
        (R : ℝ) * (H : ℝ) / 2 := by
      have h1 : ∀ h ∈ Icc 1 (H - 1),
          - (((H - h : ℕ) : ℝ) * (∑ r ∈ Icc 1 R, e ((h : ℝ) * α * (r : ℝ) ^ 2)).re) ≤
          (H : ℝ) * ((R : ℝ) / (4 * (H : ℝ))) := by
        intro h hh
        have hre : - (∑ r ∈ Icc 1 R, e ((h : ℝ) * α * (r : ℝ) ^ 2)).re ≤
            ‖∑ r ∈ Icc 1 R, e ((h : ℝ) * α * (r : ℝ) ^ 2)‖ := by
          have := Complex.re_le_norm (- ∑ r ∈ Icc 1 R, e ((h : ℝ) * α * (r : ℝ) ^ 2))
          simpa using this
        have hHh : ((H - h : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.sub_le H h
        have hnorm_lt := le_of_lt (hsmall h hh)
        have hnonneg : (0 : ℝ) ≤ ((H - h : ℕ) : ℝ) := Nat.cast_nonneg _
        calc - (((H - h : ℕ) : ℝ) * (∑ r ∈ Icc 1 R, e ((h : ℝ) * α * (r : ℝ) ^ 2)).re)
            = ((H - h : ℕ) : ℝ) * (- (∑ r ∈ Icc 1 R, e ((h : ℝ) * α * (r : ℝ) ^ 2)).re) := by ring
          _ ≤ ((H - h : ℕ) : ℝ) * ‖∑ r ∈ Icc 1 R, e ((h : ℝ) * α * (r : ℝ) ^ 2)‖ :=
              mul_le_mul_of_nonneg_left hre hnonneg
          _ ≤ (H : ℝ) * ((R : ℝ) / (4 * (H : ℝ))) :=
              mul_le_mul hHh hnorm_lt (norm_nonneg _) (le_of_lt hHR_pos)
      calc - (2 * ∑ h ∈ Icc 1 (H - 1),
              ((H - h : ℕ) : ℝ) * (∑ r ∈ Icc 1 R, e ((h : ℝ) * α * (r : ℝ) ^ 2)).re)
          = 2 * ∑ h ∈ Icc 1 (H - 1),
              (- (((H - h : ℕ) : ℝ) * (∑ r ∈ Icc 1 R, e ((h : ℝ) * α * (r : ℝ) ^ 2)).re)) := by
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
  -- Step 2: Apply van der Corput differencing to this harmonic `h`
  obtain ⟨h, hh, hS_lb⟩ := hexists_h
  rw [Finset.mem_Icc] at hh
  set δ : ℝ := (2 * (H : ℝ) * (D : ℝ) * (Q : ℝ))⁻¹ with hδ_def
  have hHR_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hDR_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hRR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hδ_pos : 0 < δ := by positivity
  have hdist_d : ∀ d ∈ Icc 1 (D - 1),
      δ ≤ |(2 * (h : ℝ) * (d : ℝ) * α) - (round (2 * (h : ℝ) * (d : ℝ) * α) : ℝ)| := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    by_contra hlt
    push Not at hlt
    set r₀ : ℕ := 2 * h * d with hr₀_def
    set m₀ : ℤ := round (2 * (h : ℝ) * (d : ℝ) * α) with hm₀_def
    have hr₀_ge1 : 1 ≤ r₀ := by
      rw [hr₀_def]
      nlinarith only [hh.1, hd.1]
    have hr₀_le_2HD : r₀ ≤ 2 * H * D := by
      rw [hr₀_def]
      have hh' : h ≤ H := by omega
      have hd' : d ≤ D := by omega
      nlinarith only [hh', hd']
    have hr₀_le : r₀ ≤ Q ^ (2 ^ (2 ^ 4)) := le_trans hr₀_le_2HD h2HD_le
    have hbad := hnone r₀ ((r₀ : ℤ) * m₀) hr₀_ge1 hr₀_le
    have hgood : |α * (r₀ : ℝ) ^ 2 - (((r₀ : ℤ) * m₀ : ℤ) : ℝ)| ≤ (Q : ℝ)⁻¹ := by
      have hfactor : α * (r₀ : ℝ) ^ 2 - (((r₀ : ℤ) * m₀ : ℤ) : ℝ) =
          (r₀ : ℝ) * (2 * (h : ℝ) * (d : ℝ) * α - (m₀ : ℝ)) := by
        rw [hr₀_def]
        push_cast
        ring
      rw [hfactor, abs_mul, abs_of_nonneg (Nat.cast_nonneg r₀)]
      have hr₀_cast : (r₀ : ℝ) ≤ 2 * (H : ℝ) * (D : ℝ) := by exact_mod_cast hr₀_le_2HD
      calc (r₀ : ℝ) * |2 * (h : ℝ) * (d : ℝ) * α - (m₀ : ℝ)|
          ≤ (2 * (H : ℝ) * (D : ℝ)) * δ :=
            mul_le_mul hr₀_cast (le_of_lt hlt) (abs_nonneg _) (by positivity)
        _ = (Q : ℝ)⁻¹ := by
            rw [hδ_def]
            field_simp [hHR_pos.ne', hDR_pos.ne', hQR_pos.ne']
    linarith only [hbad, hgood]
  have hvdc := van_der_corput_bound hδ_pos hD_ge1 hDR hdist_d
  have hLHS : 4 * (D : ℝ) * (R : ℝ) ^ 2 ≤
      ((D : ℝ) * ‖∑ r ∈ Icc 1 R, e ((h : ℝ) * α * (r : ℝ) ^ 2)‖) ^ 2 := by
    have h1 : (D : ℝ) * ((R : ℝ) / (4 * (H : ℝ))) ≤
        (D : ℝ) * ‖∑ r ∈ Icc 1 R, e ((h : ℝ) * α * (r : ℝ) ^ 2)‖ :=
      mul_le_mul_of_nonneg_left hS_lb (le_of_lt hDR_pos)
    have h2 : ((D : ℝ) * ((R : ℝ) / (4 * (H : ℝ)))) ^ 2 ≤
        ((D : ℝ) * ‖∑ r ∈ Icc 1 R, e ((h : ℝ) * α * (r : ℝ) ^ 2)‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h3 : ((D : ℝ) * ((R : ℝ) / (4 * (H : ℝ)))) ^ 2 = 4 * (D : ℝ) * (R : ℝ) ^ 2 := by
      have hD_cast : (D : ℝ) = 64 * (H : ℝ) ^ 2 := by exact_mod_cast hD_def
      field_simp [hHR_pos.ne']
      rw [hD_cast]
      ring
    linarith only [h2, h3]
  have hRHS : ((R + D : ℕ) : ℝ) * ((D : ℝ) * (R : ℝ) + (D : ℝ) ^ 2 * (2 * δ)⁻¹) ≤
      3 * (D : ℝ) * (R : ℝ) ^ 2 := by
    have hR_cast : (R : ℝ) = 2 * (H : ℝ) * (D : ℝ) ^ 2 * (Q : ℝ) := by exact_mod_cast hR_def
    have h2δ : (2 * δ)⁻¹ = (H : ℝ) * (D : ℝ) * (Q : ℝ) := by
      rw [hδ_def]
      field_simp [hHR_pos.ne', hDR_pos.ne', hQR_pos.ne']
    have hterm_eq : (D : ℝ) * (R : ℝ) + (D : ℝ) ^ 2 * (2 * δ)⁻¹ = 3 / 2 * ((D : ℝ) * (R : ℝ)) := by
      rw [h2δ, hR_cast]
      ring
    have hRD_le : ((R + D : ℕ) : ℝ) ≤ 2 * (R : ℝ) := by
      push_cast
      have hle : (D : ℝ) ≤ (R : ℝ) := by exact_mod_cast hDR
      linarith only [hle]
    rw [hterm_eq]
    have hDR_nonneg : 0 ≤ 3 / 2 * ((D : ℝ) * (R : ℝ)) := by positivity
    calc ((R + D : ℕ) : ℝ) * (3 / 2 * ((D : ℝ) * (R : ℝ)))
        ≤ (2 * (R : ℝ)) * (3 / 2 * ((D : ℝ) * (R : ℝ))) :=
          mul_le_mul_of_nonneg_right hRD_le hDR_nonneg
      _ = 3 * (D : ℝ) * (R : ℝ) ^ 2 := by ring
  have hDR2_pos : 0 < (D : ℝ) * (R : ℝ) ^ 2 := by positivity
  linarith only [hLHS, hvdc, hRHS, hDR2_pos]

end Child1

namespace E138Regularity.CubicFreezing

open Polynomial

def Partition (N : ℕ) (Q : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (b r M : ι → ℕ),
    (∀ s, 1 ≤ r s ∧ 1 ≤ M s ∧ Q (b s) (r s) (M s)) ∧
    (∀ s j, j < M s → b s + j * r s < N) ∧
    (∀ i, i < N → ∃ s j, j < M s ∧ b s + j * r s = i) ∧
    (∀ s s' j j', j < M s → j' < M s' → b s + j*r s = b s' + j'*r s' → s = s' ∧ j=j')

noncomputable def phase (x : ℝ) : ℂ := Complex.exp (2*Real.pi*Complex.I*(x:ℂ))
noncomputable def powerBudget (d : ℕ) : ℝ := ((2:ℝ)^(2^(d+4):ℕ))⁻¹

private theorem linear_recurrence (α : ℝ) (Q : ℕ) (hQ : 1 ≤ Q) :
    ∃ (r : ℕ) (z : ℤ), 1 ≤ r ∧ r ≤ Q^(2^(2^(0+1+2))) ∧
      |α*(r:ℝ)^(0+1) - z| ≤ (Q:ℝ)⁻¹ := by
  obtain ⟨k,h0,hK,h⟩ := Real.exists_nat_abs_mul_sub_round_le α (n:=Q) (by omega)
  refine ⟨k,round ((k:ℝ)*α),h0,hK.trans (Nat.le_self_pow (by positivity) Q),?_⟩
  have hQr : (0:ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have h' : |(k:ℝ)*α - round ((k:ℝ)*α)| ≤ (Q:ℝ)⁻¹ :=
    h.trans (by rw [one_div]; exact inv_anti₀ hQr (by linarith))
  simpa only [Nat.zero_add,pow_one,mul_comm α] using h'

/-- Freeze the local quadratic phases supplied by the prime cyclic cubic
inverse along a partition into ordinary integer progressions. -/
theorem freeze_quadratic (f : ℝ[X]) (hf : f.natDegree ≤ 2)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (N : ℕ)
    (large : 2/ε ≤ (N:ℝ)^powerBudget 2) :
    Partition N (fun b r m => (N:ℝ)^powerBudget 2 ≤ (m:ℝ) ∧
      ∃ w : ℂ, ‖w‖=1 ∧ ∀ j, j < m → ‖phase (f.eval ((b+j*r:ℕ):ℝ)) - w‖ ≤ ε) := by
  refine freeze_succ (Pt:=Partition) (ph:=phase) (cx:=powerBudget)
    (fun _ _ => Iff.rfl) (fun _ => rfl) (fun _ => rfl) 1 quadratic_recurrence ?_ f hf ε hε hε1 N large
  intro f hf ε hε hε1 N hN
  refine freeze_succ (Pt:=Partition) (ph:=phase) (cx:=powerBudget)
    (fun _ _ => Iff.rfl) (fun _ => rfl) (fun _ => rfl) 0 linear_recurrence ?_ f hf ε hε hε1 N hN
  intro f hf ε hε _ N hN
  exact freeze_zero (Pt:=Partition) (ph:=phase) (cx:=powerBudget)
    (fun _ _ => Iff.rfl) (fun _ => rfl) (fun _ => rfl) f hf ε hε N hN

end E138Regularity.CubicFreezing
