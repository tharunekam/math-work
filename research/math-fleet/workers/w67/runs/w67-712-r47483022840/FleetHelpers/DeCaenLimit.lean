import FleetHelpers.DeCaenRecurrence
import FleetHelpers.MissingDensity
import Mathlib.Tactic.FieldSimp

namespace FleetHelpers.DeCaenRecurrence

/-- Clear the positive binomial denominator, retaining the exact count of
missing edges. This includes equality of all arithmetic in natural numbers. -/
theorem integer_form {n k a e : ℕ} (hn : a < n) (he : e ≤ n.choose (a+1))
    (bound : ((n+1-k : ℕ) : ℝ) ≤ ((k-1).choose a : ℝ)*((n-a : ℕ) : ℝ)*
      (1-(e : ℝ)/(n.choose (a+1) : ℝ))) :
    (n+1-k)*n.choose (a+1) ≤ (k-1).choose a*(n-a)*(n.choose (a+1)-e) := by
  have pos : (0 : ℝ) < (n.choose (a+1) : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have m := mul_le_mul_of_nonneg_right bound pos.le
  have rhs : ((k-1).choose a : ℝ)*((n-a : ℕ) : ℝ)*
      (1-(e : ℝ)/(n.choose (a+1) : ℝ))*(n.choose (a+1) : ℝ) =
      ((k-1).choose a : ℝ)*((n-a : ℕ) : ℝ)*((n.choose (a+1) : ℝ)-(e : ℝ)) := by
    field_simp
    ring
  rw [rhs,← Nat.cast_sub he] at m
  exact_mod_cast m

/-- Any constant dominating the finite de Caen deficit for all orders must
dominate its limiting slope. Only the Archimedean property of the reals is used. -/
theorem slope {k a : ℕ} (hak : a < k) (d : ℝ)
    (bound : ∀ n : ℕ, k ≤ n → ((n+1-k : ℕ) : ℝ) ≤
      ((k-1).choose a : ℝ)*((n-a : ℕ) : ℝ)*(1-d)) :
    d ≤ 1-1/((k-1).choose a : ℝ) := by
  let z := ((k-1).choose a : ℝ)*(1-d)
  have orders (m : ℕ) : (m : ℝ)+1 ≤ ((m : ℝ)+((k-a : ℕ) : ℝ))*z := by
    have h := bound (m+k) (by omega)
    rw [show m+k+1-k = m+1 by omega, show m+k-a = m+(k-a) by omega] at h
    push_cast at h
    dsimp [z]
    nlinarith only [h]
  have hz : 1 ≤ z := by
    by_contra! h
    obtain ⟨m,hm⟩ := exists_nat_gt (((k-a : ℕ) : ℝ)*z/(1-z))
    have strict := (div_lt_iff₀ (show 0 < 1-z by linarith)).mp hm
    nlinarith only [strict,orders m]
  have cp : (0 : ℝ) < ((k-1).choose a : ℝ) := by
    exact_mod_cast Nat.choose_pos (show a ≤ k-1 by omega)
  have inv : 1/((k-1).choose a : ℝ) ≤ 1-d :=
    (div_le_iff₀ cp).mpr (by simpa only [mul_comm] using hz)
  linarith

/-- Finite deletion already bounds every limiting density from above by
each finite normalized density. Combined with the preceding cancellation,
de Caen's finite inequality therefore gives its limiting form. -/
theorem density_of_finite {k a : ℕ} {d : ℝ} (hak : a < k)
    (hd : Erdos712.HasDensity k (a+1) d)
    (bound : ∀ n : ℕ, k ≤ n → ((n+1-k : ℕ) : ℝ) ≤ ((k-1).choose a : ℝ)*
      ((n-a : ℕ) : ℝ)*(1-Erdos712.edgeDensity n k (a+1))) :
    d ≤ 1-1/((k-1).choose a : ℝ) := by
  apply slope hak d
  intro n hn
  have upper := Erdos712.density_le_finite (m := n) (by omega) hd
  exact (bound n hn).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

end FleetHelpers.DeCaenRecurrence
