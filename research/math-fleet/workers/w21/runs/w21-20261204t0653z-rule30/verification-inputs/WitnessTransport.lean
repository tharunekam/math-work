import FormalConjectures.Other.Rule30

/-!
# Spatial witnesses for the canonical Rule 30 seed

This module formalizes the spatial witness transport described in the released
W09 research notes. It does not construct witnesses at unbounded depths and does
not prove the open Rule 30 conjecture. All rows in `SpatialWitness` are actual
nonnegative-time states of the canonical single-black-cell seed.
-/

namespace MathFleetW21Rule30

/-- Evolve an arbitrary row by the canonical Rule 30 update. -/
def evolve : ℕ → (ℤ → Bool) → ℤ → Bool
  | 0, row => row
  | n + 1, row => Rule30.step (evolve n row)

theorem evolve_state (n s : ℕ) :
    evolve n (Rule30.state s) = Rule30.state (s + n) := by
  induction n with
  | zero => simp [evolve]
  | succ n ih =>
      calc
        evolve (n + 1) (Rule30.state s) =
            Rule30.step (evolve n (Rule30.state s)) := rfl
        _ = Rule30.step (Rule30.state (s + n)) := congrArg Rule30.step ih
        _ = Rule30.state (s + (n + 1)) := by
          rw [← Rule30.state_succ]
          congr 1
          omega

/-- Two rows agree throughout a closed integer interval. -/
def Agrees (a b : ℤ → Bool) (lo hi : ℤ) : Prop :=
  ∀ i : ℤ, lo ≤ i → i ≤ hi → a i = b i

theorem xor_left_ne {a b c : Bool} (h : a ≠ b) :
    xor a c ≠ xor b c := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- Agreement survives in the shrinking light cone. -/
theorem evolve_agrees {a b : ℤ → Bool} {lo hi : ℤ}
    (h : Agrees a b lo hi) (n : ℕ) :
    Agrees (evolve n a) (evolve n b)
      (lo + (n : ℤ)) (hi - (n : ℤ)) := by
  induction n with
  | zero => simpa [evolve, Agrees] using h
  | succ n ih =>
      intro i hil hir
      have hleft := ih (i - 1) (by omega) (by omega)
      have hcenter := ih i (by omega) (by omega)
      have hright := ih (i + 1) (by omega) (by omega)
      change xor (evolve n a (i - 1))
          (evolve n a i || evolve n a (i + 1)) =
        xor (evolve n b (i - 1))
          (evolve n b i || evolve n b (i + 1))
      rw [hleft, hcenter, hright]

/-- A leftmost difference advances right while its right-hand cone agrees. -/
theorem evolve_boundary_diff {a b : ℤ → Bool} {lo hi : ℤ}
    (hagr : Agrees a b (lo + 1) hi)
    (hne : a lo ≠ b lo) (d : ℕ)
    (hspan : lo + 2 * (d : ℤ) ≤ hi) :
    evolve d a (lo + (d : ℤ)) ≠
      evolve d b (lo + (d : ℤ)) := by
  induction d with
  | zero => simpa [evolve] using hne
  | succ d ih =>
      have hdiff := ih (by omega)
      have hag := evolve_agrees hagr d
      have hc := hag (lo + ((d + 1 : ℕ) : ℤ)) (by omega) (by omega)
      have hr := hag (lo + ((d + 1 : ℕ) : ℤ) + 1) (by omega) (by omega)
      have hl : lo + ((d + 1 : ℕ) : ℤ) - 1 = lo + (d : ℤ) := by omega
      change xor (evolve d a (lo + ((d + 1 : ℕ) : ℤ) - 1))
          (evolve d a (lo + ((d + 1 : ℕ) : ℤ)) ||
            evolve d a (lo + ((d + 1 : ℕ) : ℤ) + 1)) ≠
        xor (evolve d b (lo + ((d + 1 : ℕ) : ℤ) - 1))
          (evolve d b (lo + ((d + 1 : ℕ) : ℤ)) ||
            evolve d b (lo + ((d + 1 : ℕ) : ℤ) + 1))
      rw [hl, hc, hr]
      exact xor_left_ne hdiff

/-- An actual forward-orbit pair with a difference at `-d` and agreement ahead. -/
def SpatialWitness (d s t : ℕ) : Prop :=
  (∀ i : ℤ, -(d : ℤ) < i → i ≤ (d : ℤ) →
    Rule30.state s i = Rule30.state t i) ∧
  Rule30.state s (-(d : ℤ)) ≠ Rule30.state t (-(d : ℤ))

theorem witness_trace_agrees {d s t j : ℕ}
    (h : SpatialWitness d s t) (hj : j < d) :
    Rule30.centerColumn (s + j) = Rule30.centerColumn (t + j) := by
  have hag : Agrees (Rule30.state s) (Rule30.state t)
      (-(d : ℤ) + 1) (d : ℤ) := by
    intro i hil hir
    exact h.1 i (by omega) hir
  have hc := evolve_agrees hag j 0 (by omega) (by omega)
  simpa only [evolve_state, Rule30.centerColumn] using hc

theorem witness_trace_diff {d s t : ℕ}
    (h : SpatialWitness d s t) :
    Rule30.centerColumn (s + d) ≠ Rule30.centerColumn (t + d) := by
  have hag : Agrees (Rule30.state s) (Rule30.state t)
      (-(d : ℤ) + 1) (d : ℤ) := by
    intro i hil hir
    exact h.1 i (by omega) hir
  have hd := evolve_boundary_diff hag h.2 d (by omega)
  simpa only [neg_add_cancel, evolve_state, Rule30.centerColumn] using hd

/--
Unbounded actual spatial witnesses suffice for the exact upstream conjecture.
The hypothesis is a separate, unresolved mathematical obligation.
-/
theorem nonperiodic_of_unbounded_spatial_witnesses
    (h : ∀ D : ℕ, ∃ d : ℕ, D ≤ d ∧ ∃ s t : ℕ, SpatialWitness d s t) :
    ¬ ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ u : ℕ, N ≤ u →
      Rule30.centerColumn (u + p) = Rule30.centerColumn u := by
  rintro ⟨p, hp, N, hper⟩
  obtain ⟨d, hd, s, t, hw⟩ := h (N + p)
  have hj : d - p < d := by omega
  have heq := witness_trace_agrees hw hj
  have hdiff := witness_trace_diff hw
  have hs := hper (s + (d - p)) (by omega)
  have ht := hper (t + (d - p)) (by omega)
  have hsd : s + (d - p) + p = s + d := by omega
  have htd : t + (d - p) + p = t + d := by omega
  rw [hsd] at hs
  rw [htd] at ht
  exact hdiff (hs.trans (heq.trans ht.symm))

end MathFleetW21Rule30
