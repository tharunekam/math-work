import Mathlib

noncomputable section

namespace WastlundRouth

/-- The real part of `p * conj q`, written in real coordinates. -/
def pairing (p q : ℂ) : ℝ := p.re * q.re + p.im * q.im

/-- Consecutive chain values have nonnegative pairing and do not vanish together. -/
def admissible (p q : ℂ) : Prop := 0 ≤ pairing p q ∧ (p ≠ 0 ∨ q ≠ 0)

theorem pairing_step (s p q : ℂ) (a b : ℝ) :
    pairing ((a : ℂ) * s * p + (b : ℂ) * q) p =
      a * s.re * (p.re ^ 2 + p.im ^ 2) + b * pairing p q := by
  simp only [pairing, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- One division-free Routh step also works on the imaginary axis. -/
theorem step_admissible {s p q : ℂ} {a b : ℝ} (hs : 0 ≤ s.re)
    (ha : 0 ≤ a) (hb : 0 < b) (h : admissible p q) :
    admissible ((a : ℂ) * s * p + (b : ℂ) * q) p := by
  constructor
  · rw [pairing_step]
    exact add_nonneg (mul_nonneg (mul_nonneg ha hs)
      (add_nonneg (sq_nonneg _) (sq_nonneg _))) (mul_nonneg hb.le h.1)
  · by_cases hp : p = 0
    · have hq : q ≠ 0 := h.2.resolve_left (fun hn => hn hp)
      have hbc : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
      left
      simpa [hp] using mul_ne_zero hbc hq
    · exact Or.inr hp

theorem sum_ne_zero {p q : ℂ} (h : admissible p q) : p + q ≠ 0 := by
  intro hz
  have hq : q = -p := by
    calc
      q = (p + q) - p := by abel
      _ = -p := by rw [hz, zero_sub]
  have hg := h.1
  rw [hq] at hg
  simp only [pairing, Complex.neg_re, Complex.neg_im] at hg
  have hsq : Complex.normSq p = 0 := by
    rw [Complex.normSq_apply]
    nlinarith [sq_nonneg p.re, sq_nonneg p.im]
  have hp : p = 0 := by simpa using hsq
  have hq0 : q = 0 := by simp [hq, hp]
  exact h.2.elim (fun hn => hn hp) (fun hn => hn hq0)

/-- A finite Routh chain ending at a nonzero value followed by zero has a
nonvanishing initial sum everywhere in the closed right half-plane. -/
theorem chain_sum_ne_zero (n : ℕ) (p : ℕ → ℂ) (a b : ℕ → ℝ) {s : ℂ}
    (hs : 0 ≤ s.re) (ha : ∀ j < n, 0 ≤ a j) (hb : ∀ j < n, 0 < b j)
    (hstep : ∀ j < n, p j = (a j : ℂ) * s * p (j + 1) + (b j : ℂ) * p (j + 2))
    (hlast : p n ≠ 0) (hend : p (n + 1) = 0) : p 0 + p 1 ≠ 0 := by
  have terminal : admissible (p n) (p (n + 1)) := by
    rw [hend]
    exact ⟨by simp [pairing], Or.inl hlast⟩
  have back (k : ℕ) : ∀ j : ℕ, j + k = n → admissible (p j) (p (j + 1)) := by
    induction k with
    | zero =>
        intro j hj
        have he : j = n := by omega
        simpa only [he] using terminal
    | succ k ih =>
        intro j hj
        have hjn : j < n := by omega
        have prior := ih (j + 1) (by omega)
        rw [hstep j hjn]
        exact step_admissible hs (ha j hjn) (hb j hjn) prior
  exact sum_ne_zero (back n 0 (by omega))

/-- Polynomial form of the chain criterion, with real coefficients evaluated at `s : ℂ`. -/
theorem polynomial_chain_ne_zero (n : ℕ) (P : ℕ → Polynomial ℝ) (a b : ℕ → ℝ)
    {s : ℂ} (hs : 0 ≤ s.re) (ha : ∀ j < n, 0 ≤ a j) (hb : ∀ j < n, 0 < b j)
    (hstep : ∀ j < n, P j = Polynomial.C (a j) * Polynomial.X * P (j + 1) +
      Polynomial.C (b j) * P (j + 2)) {c : ℝ} (hc : c ≠ 0)
    (hlast : P n = Polynomial.C c) (hend : P (n + 1) = 0) :
    (P 0 + P 1).eval₂ (algebraMap ℝ ℂ) s ≠ 0 := by
  rw [Polynomial.eval₂_add]
  apply chain_sum_ne_zero n (fun j => (P j).eval₂ (algebraMap ℝ ℂ) s) a b hs ha hb
  · intro j hj
    simp [hstep j hj, Polynomial.eval₂_mul]
  · simpa [hlast] using (show (c : ℂ) ≠ 0 by exact_mod_cast hc)
  · simp [hend]

end WastlundRouth
