import Rule30WestSensitivity

/-! Exact research reformulation. For each candidate period p, sample the
true center only on its first p positions at the proposed onset. After that
the right half uses the sampled periodic clock, even if the real clock would
disagree. None of the open Rule 30 conjectures are proof inputs. -/

namespace W51.RootCriterion

def guess (N p t : ℕ) : Bool := Rule30.centerColumn (N + t % p)

def eastOne (N p t : ℕ) : Bool :=
  W51.ForcedEast.east (guess N p)
    (fun j => Rule30.state N ((j + 1 : ℕ) : ℤ)) t 1

def requiredWest (N p d : ℕ) : Bool :=
  W51.WestInverse.decode (guess N p) (eastOne N p) d 0

theorem all_depths_iff (N p : ℕ) :
    (∀ d, requiredWest N p d = Rule30.state N (-(d : ℤ))) ↔
    ∀ t, guess N p t = Rule30.centerColumn (N + t) := by
  constructor
  · intro h t
    exact ((W51.WestInverse.forced_window_iff N t (guess N p)).mp
      (fun d _ => h d)) t (Nat.le_refl _)
  · intro h d
    exact ((W51.WestInverse.forced_window_iff N d (guess N p)).mpr
      (fun i _ => h i)) d (Nat.le_refl _)

theorem clock_iff_samples (N p : ℕ) :
    (∀ t : ℕ, N ≤ t → Rule30.centerColumn (t + p) = Rule30.centerColumn t) ↔
    ∀ t, guess N p t = Rule30.centerColumn (N + t) := by
  constructor
  · intro h t
    have iter (r q : ℕ) :
        Rule30.centerColumn (N + r + p * q) = Rule30.centerColumn (N + r) := by
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ, ← Nat.add_assoc]
        exact (h _ (by omega)).trans ih
    have ht : N + t % p + p * (t / p) = N + t := by
      rw [Nat.add_assoc, Nat.mod_add_div]
    have hs := iter (t % p) (t / p)
    rw [ht] at hs
    exact hs.symm
  · intro h t ht
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
    calc
      Rule30.centerColumn (N + s + p) = guess N p (s + p) := by
        simpa only [Nat.add_assoc] using (h (s + p)).symm
      _ = guess N p s := by simp [guess]
      _ = Rule30.centerColumn (N + s) := h s

/-- The full upstream type is equivalent to finding one inconsistent
initial western bit for *every* proposed period and onset. This lemma
proves that equivalence; it does not supply those infinitely many bits. -/
theorem root_iff_inverse_mismatch :
    (type_of% @Rule30.centerColumn_not_eventually_periodic) ↔
      ∀ p : ℕ, 0 < p → ∀ N : ℕ, ∃ d : ℕ,
        requiredWest N p d ≠ Rule30.state N (-(d : ℤ)) := by
  classical
  constructor
  · intro h p hp N
    by_contra no
    have eqs : ∀ d, requiredWest N p d = Rule30.state N (-(d : ℤ)) := by
      intro d
      by_contra bad
      exact no ⟨d, bad⟩
    exact h ⟨p, hp, N, (clock_iff_samples N p).mpr ((all_depths_iff N p).mp eqs)⟩
  · rintro witnesses ⟨p, hp, N, per⟩
    obtain ⟨d, bad⟩ := witnesses p hp N
    exact bad (((all_depths_iff N p).mpr ((clock_iff_samples N p).mp per)) d)

#print axioms root_iff_inverse_mismatch

end W51.RootCriterion
