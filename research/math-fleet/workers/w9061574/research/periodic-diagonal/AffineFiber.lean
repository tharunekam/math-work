import DiagonalCover

namespace Erdos203Work.PeriodicDiagonal

/-- A congruence `a*k+b*l ≡ c [MOD n]` certifying a divisor p. -/
structure AffineFiber where
  p : ℕ
  base : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  n : ℕ

/-- The base generates the powers used by this fiber. -/
abbrev AffineFiber.Valid (r : AffineFiber) (A m : ℕ) : Prop :=
  1 < r.p ∧ r.p ≤ m ∧ r.p ∣ A ∧
  r.base ^ r.n ≡ 1 [MOD r.p] ∧ r.base ^ r.a ≡ 2 [MOD r.p] ∧
  r.base ^ r.b ≡ 3 [MOD r.p] ∧ r.p ∣ r.base ^ r.c * m + 1

def AffineFiber.Hit (r : AffineFiber) (k l : ℕ) : Prop :=
  r.a * k + r.b * l ≡ r.c [MOD r.n]

theorem AffineFiber.protected_of_hit (r : AffineFiber) {A m k l : ℕ}
    (h : r.Valid A m) (hit : r.Hit k l) : Protected A m (2 ^ k * 3 ^ l) := by
  obtain ⟨hp, hle, hdvd, hperiod, htwo, hthree, htarget⟩ := h
  have hpowers : r.base ^ (r.a * k + r.b * l) ≡ 2 ^ k * 3 ^ l [MOD r.p] := by
    rw [pow_add, pow_mul, pow_mul]
    exact (htwo.pow k).mul (hthree.pow l)
  have hred := power_mod_period hperiod (r.a * k + r.b * l)
  rw [show (r.a * k + r.b * l) % r.n = r.c % r.n from hit] at hred
  have he := hpowers.symm.trans (hred.trans (power_mod_period hperiod r.c).symm)
  exact ⟨r.p, hp, hle, hdvd,
    (Nat.ModEq.dvd_iff ((he.mul_right m).add_right 1) (dvd_refl _)).2 htarget⟩

end Erdos203Work.PeriodicDiagonal
