import Mathlib

namespace E138Regularity

/-- Coordinates on an increasing progression inside [1,N]. -/
structure Window (N : ℕ) where
  start : ℕ
  step : ℕ
  len : ℕ
  positive : 0 < step
  fit : ∀ t : ℕ, 1 ≤ t → t ≤ len → 1 ≤ start + t * step ∧ start + t * step ≤ N

def Window.colour {N : ℕ} (W : Window N) (χ : ℕ → Fin 2) (t : ℕ) : Fin 2 :=
  χ (W.start + t * W.step)

def Window.full (N : ℕ) : Window N where
  start := 0
  step := 1
  len := N
  positive := by decide
  fit t ht hN := by simpa using And.intro ht hN

def Window.restrict {N : ℕ} (W : Window N) (V : Window W.len) : Window N where
  start := W.start + V.start * W.step
  step := V.step * W.step
  len := V.len
  positive := Nat.mul_pos V.positive W.positive
  fit t ht hm := by
    obtain ⟨hv, hl⟩ := V.fit t ht hm
    simpa only [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc] using W.fit _ hv hl

@[simp] theorem Window.restrict_colour {N : ℕ} (W : Window N) (V : Window W.len)
    (χ : ℕ → Fin 2) : (W.restrict V).colour χ = V.colour (W.colour χ) := by
  funext t
  simp only [Window.restrict, Window.colour, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

noncomputable def density (χ : ℕ → Fin 2) (M : ℕ) : ℝ :=
  (((Finset.Icc 1 M).filter (fun i => χ i = 0)).card : ℝ) / M

theorem density_nonneg (χ : ℕ → Fin 2) (M : ℕ) : 0 ≤ density χ M := by
  unfold density
  positivity

theorem density_le_one (χ : ℕ → Fin 2) (M : ℕ) : density χ M ≤ 1 := by
  rcases M with _ | M
  · simp [density]
  · unfold density
    apply (div_le_one (by positivity)).2
    exact_mod_cast (Finset.card_filter_le (Finset.Icc 1 (M+1)) (fun i => χ i = 0)).trans
      (by simp [Nat.card_Icc])

end E138Regularity
