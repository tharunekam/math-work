import Mathlib

/-!
Finite comparison lemmas for the reverse matching queue.
These lemmas do not by themselves assert the physical matching conjecture.
-/

namespace WastlundReverseBarrier

noncomputable section

theorem complex_step
    (D a b c h z z₁ z₂ z₃ : ℂ) (V V₁ V₂ V₃ : ℝ)
    (hD : 0 < D.re)
    (hrow : D * z = a * z₁ + b * z₂ + c * z₃ + h)
    (h₁ : ‖z₁‖ ≤ V₁) (h₂ : ‖z₂‖ ≤ V₂) (h₃ : ‖z₃‖ ≤ V₃)
    (hbar : ‖a‖ * V₁ + ‖b‖ * V₂ + ‖c‖ * V₃ + ‖h‖ ≤ D.re * V) :
    ‖z‖ ≤ V := by
  have ht :
      ‖a * z₁ + b * z₂ + c * z₃ + h‖ ≤
        ‖a‖ * ‖z₁‖ + ‖b‖ * ‖z₂‖ + ‖c‖ * ‖z₃‖ + ‖h‖ := by
    calc
      ‖a * z₁ + b * z₂ + c * z₃ + h‖
          ≤ ‖a * z₁ + b * z₂ + c * z₃‖ + ‖h‖ := norm_add_le _ _
      _ ≤ (‖a * z₁ + b * z₂‖ + ‖c * z₃‖) + ‖h‖ :=
        by
          have htri := norm_add_le (a * z₁ + b * z₂) (c * z₃)
          linarith
      _ ≤ ((‖a * z₁‖ + ‖b * z₂‖) + ‖c * z₃‖) + ‖h‖ :=
        by
          have htri := norm_add_le (a * z₁) (b * z₂)
          linarith
      _ = ‖a‖ * ‖z₁‖ + ‖b‖ * ‖z₂‖ + ‖c‖ * ‖z₃‖ + ‖h‖ := by
        simp only [norm_mul]
  have hp : D.re * ‖z‖ ≤ D.re * V := by
    calc
      D.re * ‖z‖ ≤ ‖D‖ * ‖z‖ :=
        mul_le_mul_of_nonneg_right (Complex.re_le_norm D) (norm_nonneg _)
      _ = ‖a * z₁ + b * z₂ + c * z₃ + h‖ := by rw [← norm_mul, hrow]
      _ ≤ ‖a‖ * ‖z₁‖ + ‖b‖ * ‖z₂‖ + ‖c‖ * ‖z₃‖ + ‖h‖ := ht
      _ ≤ ‖a‖ * V₁ + ‖b‖ * V₂ + ‖c‖ * V₃ + ‖h‖ := by gcongr
      _ ≤ D.re * V := hbar
  by_contra hf
  exact (not_lt_of_ge hp) (mul_lt_mul_of_pos_left (lt_of_not_ge hf) hD)

theorem triangular
    (k : ℕ) (D a b c h E : ℕ → ℕ → ℂ) (V : ℕ → ℕ → ℝ)
    (hzero : ∀ s, s ≤ k → ‖E s 0‖ ≤ V s 0)
    (hD : ∀ s d, s ≤ k → 0 < d → d ≤ s → 0 < (D s d).re)
    (hrow : ∀ s d, s ≤ k → 0 < d → d ≤ s →
      D s d * E s d =
        a s d * E (s - 1) (min d (s - 1)) +
        b s d * E (s - 1) (d - 1) +
        c s d * E s (d - 1) + h s d)
    (hbar : ∀ s d, s ≤ k → 0 < d → d ≤ s →
      ‖a s d‖ * V (s - 1) (min d (s - 1)) +
        ‖b s d‖ * V (s - 1) (d - 1) +
        ‖c s d‖ * V s (d - 1) + ‖h s d‖ ≤
          (D s d).re * V s d) :
    ∀ s d, s ≤ k → d ≤ s → ‖E s d‖ ≤ V s d := by
  have aux : ∀ t s d, s + d = t → s ≤ k → d ≤ s → ‖E s d‖ ≤ V s d := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro s d hsum hsk hds
      by_cases hd : d = 0
      · subst d
        exact hzero s hsk
      have hdp : 0 < d := Nat.pos_of_ne_zero hd
      have hsp : 0 < s := lt_of_lt_of_le hdp hds
      have h₁ : ‖E (s - 1) (min d (s - 1))‖ ≤
          V (s - 1) (min d (s - 1)) :=
        ih ((s - 1) + min d (s - 1)) (by omega)
          (s - 1) (min d (s - 1)) rfl (by omega) (min_le_right _ _)
      have h₂ : ‖E (s - 1) (d - 1)‖ ≤ V (s - 1) (d - 1) :=
        ih ((s - 1) + (d - 1)) (by omega)
          (s - 1) (d - 1) rfl (by omega) (by omega)
      have h₃ : ‖E s (d - 1)‖ ≤ V s (d - 1) :=
        ih (s + (d - 1)) (by omega) s (d - 1) rfl hsk (by omega)
      exact complex_step _ _ _ _ _ _ _ _ _ _ _ _ _
        (hD s d hsk hdp hds) (hrow s d hsk hdp hds)
        h₁ h₂ h₃ (hbar s d hsk hdp hds)
  intro s d hsk hds
  exact aux (s + d) s d rfl hsk hds

def potential (k s d α β : ℝ) : ℝ :=
  (d / s) * (α * (k - s) + β)

theorem uniform_deletion
    (k s d α β : ℝ) (hs : 1 < s) :
    (1 - d / s) * potential k (s - 1) d α β +
        (d / s) * potential k (s - 1) (d - 1) α β -
        potential k s d α β = α * (d / s) := by
  have hs0 : s ≠ 0 := by linarith
  have ht0 : s - 1 ≠ 0 := by linarith
  dsimp [potential]
  field_simp
  ring

theorem independent_deletion (k s d α β : ℝ) :
    d * (potential k s (d - 1) α β - potential k s d α β) =
      -potential k s d α β := by
  simp only [potential, div_eq_mul_inv]
  ring

theorem extinction_bound (k α β : ℝ)
    (hk : 1 ≤ k) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    -potential k 1 1 α β ≤ α := by
  have hx : 0 ≤ α * (k - 1) := mul_nonneg hα (sub_nonneg.mpr hk)
  simp only [potential, div_one, one_mul]
  linarith

def slope (κ B q ρ : ℝ) : ℝ := (κ + B * q) / ρ

def intercept (a κ B q ρ : ℝ) : ℝ :=
  a * (slope κ B q ρ + q) / (ρ + B)

theorem drift_identity (a κ B q ρ e l : ℝ)
    (hρ : ρ ≠ 0) (hs : ρ + B ≠ 0) :
    (ρ + B) * (slope κ B q ρ * e + intercept a κ B q ρ) -
        l * slope κ B q ρ - (κ * e + q * l) =
      (slope κ B q ρ + q) * (a + B * e - l) := by
  dsimp [slope, intercept]
  field_simp
  ring

theorem drift_bound (a κ B q ρ e l : ℝ)
    (hκ : 0 ≤ κ) (hB : 0 ≤ B) (hq : 0 ≤ q)
    (hρ : 0 < ρ) (hl : l ≤ a + B * e) :
    κ * e + q * l ≤
      (ρ + B) * (slope κ B q ρ * e + intercept a κ B q ρ) -
        l * slope κ B q ρ := by
  have hα : 0 ≤ slope κ B q ρ :=
    div_nonneg (add_nonneg hκ (mul_nonneg hB hq)) hρ.le
  have hpos : 0 ≤
      (slope κ B q ρ + q) * (a + B * e - l) :=
    mul_nonneg (add_nonneg hα hq) (sub_nonneg.mpr hl)
  have heq := drift_identity a κ B q ρ e l (ne_of_gt hρ)
    (ne_of_gt (add_pos_of_pos_of_nonneg hρ hB))
  linarith

theorem intercept_formula (a κ B q ρ : ℝ)
    (hρ : ρ ≠ 0) (hs : ρ + B ≠ 0) :
    intercept a κ B q ρ =
      a * (κ / (ρ * (ρ + B)) + q / ρ) := by
  dsimp [intercept, slope]
  field_simp
  ring

theorem intercept_nonnegative (a κ B q ρ : ℝ)
    (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hB : 0 ≤ B)
    (hq : 0 ≤ q) (hρ : 0 < ρ) :
    0 ≤ intercept a κ B q ρ := by
  have hα : 0 ≤ slope κ B q ρ :=
    div_nonneg (add_nonneg hκ (mul_nonneg hB hq)) hρ.le
  exact div_nonneg (mul_nonneg ha (add_nonneg hα hq))
    (add_nonneg hρ.le hB)

theorem numerical_margin (a η ρ : ℝ)
    (_ha : 0 ≤ a) (hη : 0 < η) (hη1 : η ≤ 1)
    (haη : a ≤ η ^ 2 / 20) (hρη : 3 * η / 4 ≤ ρ) :
    a / ρ ^ 2 + 2 * a / ρ ≤ (2 : ℝ) / 9 := by
  have hρ : 0 < ρ := by linarith
  have hsq := mul_self_le_mul_self (by positivity : 0 ≤ 3 * η / 4) hρη
  have h₁ : a / ρ ^ 2 ≤ (4 : ℝ) / 45 := by
    apply (div_le_iff₀ (sq_pos_of_pos hρ)).2
    nlinarith
  have hprod := mul_le_mul_of_nonneg_left hρη hη.le
  have h₂ : 2 * a / ρ ≤ 2 * η / 15 := by
    apply (div_le_iff₀ hρ).2
    nlinarith
  linarith

end

end WastlundReverseBarrier
