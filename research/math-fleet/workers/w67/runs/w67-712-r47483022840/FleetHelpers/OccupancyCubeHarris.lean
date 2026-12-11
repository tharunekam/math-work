import Mathlib

namespace FleetHelpers.OccupancyCubeHarris

/-- Recursive product Bernoulli expectation. The function is evaluated only
on lists of the specified length. -/
def mean (p : ℕ → ℝ) : ℕ → (List Bool → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => (1-p n)*mean p n (fun xs => f (false :: xs)) +
      p n * mean p n (fun xs => f (true :: xs))

/-- Increasing on the length-n Boolean cube, specified recursively. -/
def Increasing : ℕ → (List Bool → ℝ) → Prop
  | 0, _ => True
  | n+1, f => Increasing n (fun xs => f (false :: xs)) ∧
      Increasing n (fun xs => f (true :: xs)) ∧
      (∀ xs : List Bool, xs.length = n → f (false :: xs) ≤ f (true :: xs))

theorem mean_mono (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (n : ℕ) : ∀ f g : List Bool → ℝ,
    (∀ xs : List Bool, xs.length = n → f xs ≤ g xs) →
    mean p n f ≤ mean p n g := by
  induction n with
  | zero =>
    intro f g h
    exact h [] rfl
  | succ n ih =>
    intro f g h
    have h0 : mean p n (fun xs => f (false :: xs)) ≤
        mean p n (fun xs => g (false :: xs)) :=
      ih _ _ (fun xs hx => h (false :: xs) (by simp [hx]))
    have h1 : mean p n (fun xs => f (true :: xs)) ≤
        mean p n (fun xs => g (true :: xs)) :=
      ih _ _ (fun xs hx => h (true :: xs) (by simp [hx]))
    simp only [mean]
    exact add_le_add (mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr (hp' n)))
      (mul_le_mul_of_nonneg_left h1 (hp n))

theorem mean_const (p : ℕ → ℝ) (n : ℕ) (c : ℝ) :
    mean p n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [mean, ih]
    ring

theorem conditional_step (p a b c d e f : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hab : a ≤ b) (hcd : c ≤ d)
    (he : a*c ≤ e) (hf : b*d ≤ f) :
    ((1-p)*a+p*b)*((1-p)*c+p*d) ≤ (1-p)*e+p*f := by
  have h : 0 ≤ p*(1-p)*(b-a)*(d-c) :=
    mul_nonneg (mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hp'))
      (sub_nonneg.mpr hab)) (sub_nonneg.mpr hcd)
  have hcov : (1-p)*(a*c)+p*(b*d) -
      ((1-p)*a+p*b)*((1-p)*c+p*d) = p*(1-p)*(b-a)*(d-c) := by ring
  calc
    _ ≤ (1-p)*(a*c)+p*(b*d) := by rw [← hcov] at h; linarith
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hp'))
      (mul_le_mul_of_nonneg_left hf hp)

/-- Positive association on arbitrary finite product Bernoulli cubes,
with nonidentical coordinate probabilities. -/
theorem harris (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (n : ℕ) : ∀ f g : List Bool → ℝ, Increasing n f → Increasing n g →
    mean p n f * mean p n g ≤ mean p n (fun xs => f xs * g xs) := by
  induction n with
  | zero =>
    intro f g hf hg
    exact le_rfl
  | succ n ih =>
    intro f g hf hg
    rcases hf with ⟨hf0, hf1, hf01⟩
    rcases hg with ⟨hg0, hg1, hg01⟩
    have ha := mean_mono p hp hp' n _ _ hf01
    have hb := mean_mono p hp hp' n _ _ hg01
    have hc := ih _ _ hf0 hg0
    have hd := ih _ _ hf1 hg1
    simp only [mean]
    exact conditional_step (p n) _ _ _ _ _ _ (hp n) (hp' n) ha hb hc hd

theorem capped_add_assoc (cap a b c : ℕ) :
    min cap (min cap (a+b)+c) = min cap (a+min cap (b+c)) := by
  omega

end FleetHelpers.OccupancyCubeHarris
