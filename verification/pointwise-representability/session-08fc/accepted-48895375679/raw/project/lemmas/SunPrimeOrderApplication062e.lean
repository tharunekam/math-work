import lemmas.SunPrimeOrderBridge062e

/-!
# From zero-based sieve survivors to shifted natural residuals

Session sess-20261210-0106-062e. Application of the prime-order peeling
argument of sess-20261208-1450-91c7b2. The uniform count is a separate
premise. Prime 3 and primes above 9239 are outside this result.
-/

namespace SunPrimeOrderApplication062e

open SunPrimeOrderBridge062e SunPrimeOrderData062e

/-- Feasibility makes truncated subtraction agree with ring subtraction. -/
theorem dvd_residual_iff_bad {p n α β b d : ℕ}
    (fit : α * 9 ^ b + β * 25 ^ d ≤ n) :
    p ∣ n - α * 9 ^ b - β * 25 ^ d ↔ Bad p α n β d b := by
  unfold Bad
  rw [Nat.sub_sub, ← Nat.modEq_iff_dvd' fit, ← ZMod.natCast_eq_natCast_iff,
    eq_sub_iff_add_eq]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- Translate a class without assuming that the residue is normalized
or large enough for direct natural subtraction. -/
theorem unshift_class {b s m f : ℕ} (hm : 0 < m)
    (h : (b + s) % m = f % m) : b % m = (m * s + f - s) % m := by
  have hle : s ≤ m * s + f :=
    Nat.le_trans (Nat.le_mul_of_pos_left s hm) (Nat.le_add_right _ _)
  have he : (b + s) % m = (m * s + f - s + s) % m := by
    rw [Nat.sub_add_cancel hle, Nat.mul_add_mod]
    exact h
  exact Nat.ModEq.add_right_cancel' (n := m) (a := b) (b := m * s + f - s) s he

/-- One assignment suffices for the entire translated window. -/
theorem exists_residual_sieve {α : ℕ} (hα : α = 1 ∨ α = 4)
    (n β d s : ℕ) :
    ∃ forbidden : ℕ → ℕ, ∀ b : ℕ,
      (∀ r ∈ rows, b % r.2 ≠ forbidden r.1 % r.2) →
      α * 9 ^ (b + s) + β * 25 ^ d ≤ n →
      ∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ 9239 → p % 4 = 3 →
        ¬ p ∣ n - α * 9 ^ (b + s) - β * 25 ^ d := by
  obtain ⟨f, hf⟩ := exists_total_forbidden_family hα n β d
  refine ⟨fun p => orderOf (9 : ZMod p) * s + f p - s, ?_⟩
  intro b hsafe fit p hp hlo hhi hmod hd
  obtain ⟨m, hr⟩ := rows_complete hp hlo hhi hmod
  obtain ⟨hm, horder⟩ := row_order_positive hr
  have hbad := (dvd_residual_iff_bad fit).mp hd
  have hmod' : (b + s) % m = f p % m := hf (p, m) hr (b + s) hbad
  apply hsafe (p, m) hr
  change b % m = (orderOf (9 : ZMod p) * s + f p - s) % m
  rw [horder]
  exact unshift_class hm hmod'

/-- The uniform counting premise consumed by this application. -/
def Counted (M R : ℕ) : Prop :=
  ∀ f : ℕ → ℕ, ∃ bs : List ℕ, bs.Nodup ∧ R ≤ bs.length ∧
    ∀ b ∈ bs, b < M ∧ ∀ r ∈ rows, b % r.2 ≠ f r.1 % r.2

/-- Keep the same distinct indices and lower bound. For the original
shift by two the window ends at M + 1, so the size check at that
endpoint ensures every residual is positive. -/
theorem counted_positive_residuals {M R α n β d : ℕ}
    (count : Counted M R) (hα : α = 1 ∨ α = 4)
    (hsize : α * 9 ^ (M + 1) + β * 25 ^ d < n) :
    ∃ bs : List ℕ, bs.Nodup ∧ R ≤ bs.length ∧ ∀ b ∈ bs,
      b < M ∧ 0 < n - α * 9 ^ (b + 2) - β * 25 ^ d ∧
        ∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ 9239 → p % 4 = 3 →
          ¬ p ∣ n - α * 9 ^ (b + 2) - β * 25 ^ d := by
  obtain ⟨f, hf⟩ := exists_residual_sieve hα n β d 2
  obtain ⟨bs, hnd, hlen, hall⟩ := count f
  refine ⟨bs, hnd, hlen, ?_⟩
  intro b hb
  obtain ⟨hlt, hsafe⟩ := hall b hb
  have hpow : α * 9 ^ (b + 2) ≤ α * 9 ^ (M + 1) :=
    Nat.mul_le_mul_left α (Nat.pow_le_pow_right (by decide) (by omega))
  have hfit : α * 9 ^ (b + 2) + β * 25 ^ d < n := by omega
  exact ⟨hlt, by omega, hf b hsafe hfit.le⟩

end SunPrimeOrderApplication062e

#print axioms SunPrimeOrderApplication062e.dvd_residual_iff_bad
#print axioms SunPrimeOrderApplication062e.unshift_class
#print axioms SunPrimeOrderApplication062e.exists_residual_sieve
#print axioms SunPrimeOrderApplication062e.counted_positive_residuals
