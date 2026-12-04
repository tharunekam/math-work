import W21Rule30.InverseMarker
import W21Rule30.SeedSupport

/-! An actual-seed bound for comparison to a background with uniformly
spaced inverse markers. No periodicity of the center is assumed or excluded. -/
namespace MathFleetW21Rule30

def DenseInverseMarkers (row : ℤ → Bool) (S : ℤ) : Prop :=
  ∀ p : ℤ, ∃ q : ℤ, p < q ∧ q ≤ p + S ∧
    row q = false ∧ row (q + 1) = true ∧ row (q + 2) = false

/-- Reverse n steps, paying S+2 cells at the right endpoint per step.
The left endpoint moves one cell west per step. -/
theorem seed_inverse_markers_n
    (B : ℕ → ℤ → Bool) (hB : ∀ k, B (k + 1) = Rule30.step (B k))
    (t n : ℕ) (A E S : ℤ)
    (hm : ∀ k : ℕ, k < n → DenseInverseMarkers (B (t + k + 1)) S)
    (matchAt : ∀ i : ℤ, A + (n : ℤ) ≤ i → i ≤ E + (n : ℤ) * (S + 2) →
      Rule30.state (t + n) i = B (t + n) i) :
    ∀ i : ℤ, A ≤ i → i ≤ E → Rule30.state t i = B t i := by
  induction n with
  | zero => simpa using matchAt
  | succ n ih =>
    apply ih (fun k hk => hm k (by omega))
    have markers := hm n (Nat.lt_succ_self n)
    rw [hB] at markers
    have hg : ∀ i : ℤ, A + ((n : ℤ) + 1) ≤ i →
        i ≤ E + ((n : ℤ) + 1) * (S + 2) →
        Rule30.step (Rule30.state (t+n)) i = Rule30.step (B (t+n)) i := by
      intro i h₁ h₂
      have h := matchAt i (by simpa only [Nat.cast_succ] using h₁)
        (by simpa only [Nat.cast_succ] using h₂)
      simpa only [Nat.add_succ, Rule30.state_succ, hB] using h
    have back := inverse_marker_interval (Rule30.state (t+n)) (B (t+n))
      (A + ((n : ℤ) + 1)) (E + ((n : ℤ) + 1) * (S + 2)) S markers hg
    intro i hi hj
    apply back i (by omega)
    rw [add_mul, one_mul]
    linarith

/-- If the comparison dynamics contains a black cell in every S-cell
window at the early age and dense inverse markers during the next n
updates, its match at depth C from the true seed's front has a length cap. -/
theorem no_long_marker_background_at_seed_front
    (B : ℕ → ℤ → Bool) (hB : ∀ k, B (k + 1) = Rule30.step (B k))
    (t n : ℕ) (C L S : ℤ)
    (hm : ∀ k : ℕ, k < n → DenseInverseMarkers (B (t + k + 1)) S)
    (hb : ∀ a : ℤ, ∃ j : ℤ, a ≤ j ∧ j < a + S ∧ B t j = true)
    (reach : C + S ≤ 2 * (n : ℤ))
    (width : S + ((n : ℤ) * (S + 1)) ≤ L) :
    ¬ ∀ j : ℤ, -((t+n : ℕ) : ℤ) + C ≤ j →
      j < -((t+n : ℕ) : ℤ) + C + L →
      Rule30.state (t+n) j = B (t+n) j := by
  intro agrees
  let a : ℤ := -((t+n : ℕ) : ℤ) + C - (n : ℤ)
  obtain ⟨j, hj, hjs, hblack⟩ := hb a
  have back := seed_inverse_markers_n B hB t n a (a+S-1) S hm (by
    intro i hi hu
    apply agrees i
    · dsimp [a] at hi
      omega
    · dsimp [a] at hu
      simp only [mul_add, mul_one] at width hu
      rw [Nat.cast_add]
      linarith)
  have equality := back j hj (by omega)
  have white : j < -(t : ℤ) := by
    dsimp [a] at hjs
    push_cast at hjs
    omega
  rw [state_eq_false_of_lt_neg_time t j white, hblack] at equality
  contradiction

end MathFleetW21Rule30
