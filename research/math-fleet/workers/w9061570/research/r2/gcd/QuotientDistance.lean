import CompositeWindowSuite

namespace W9061570.CompositeWindows

theorem step_gcd {x y w L : ℕ} (h : y + w = L * x) :
    Nat.gcd x y = Nat.gcd x w := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left x y)
    have ha : Nat.gcd x y ∣ L * x :=
      (Nat.gcd_dvd_left x y).trans (dvd_mul_left _ _)
    rw [← h] at ha
    simpa using Nat.dvd_sub ha (Nat.gcd_dvd_right x y)
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left x w)
    have ha : Nat.gcd x w ∣ L * x :=
      (Nat.gcd_dvd_left x w).trans (dvd_mul_left _ _)
    rw [← h] at ha
    simpa using Nat.dvd_sub ha (Nat.gcd_dvd_right x w)

theorem quotient_distance_period {A B D : ℕ} {Q : ℕ → ℕ} (hB : 0 < B) (hD : 0 < D)
    (hf : ∀ n, D * Q n = A * B ^ n + 1) (hstep : B ≡ 1 [MOD D]) (d : ℕ) :
    ∃ w : ℕ, B ^ d = 1 + D * w ∧
      (∀ n, Nat.gcd (Q n) (Q (n+d)) = Nat.gcd (Q n) w) ∧
      Function.Periodic (fun n => Nat.gcd (Q n) (Q (n+d))) d := by
  have hpow : B ^ d ≡ 1 [MOD D] := by simpa only [one_pow] using hstep.pow d
  obtain ⟨w, hw0⟩ := hpow.symm.dvd'
  have hBp : 0 < B ^ d := pow_pos hB d
  have hw : B ^ d = 1 + D * w := by omega
  have he : ∀ n, Q (n+d) + w = B ^ d * Q n := by
    intro n
    have hshift := quotient_shift (n := n) (s := w) (z := 1) hD hf
      (show B ^ d = 1 + D * w * 1 by simpa only [Nat.mul_one] using hw)
    calc
      Q (n+d) + w = Q n + (A * B ^ n + 1) * w := by rw [hshift]; ring
      _ = B ^ d * Q n := by rw [← hf n, hw]; ring
  have hfix : ∀ n, Nat.gcd (Q n) (Q (n+d)) = Nat.gcd (Q n) w :=
    fun n => step_gcd (he n)
  have hperiod : B ^ d ≡ 1 [MOD w] := by
    rw [hw]
    simp [Nat.ModEq, Nat.add_mod]
  refine ⟨w, hw, hfix, ?_⟩
  intro n
  change Nat.gcd (Q (n+d)) (Q ((n+d)+d)) = Nat.gcd (Q n) (Q (n+d))
  rw [hfix (n+d), hfix n]
  apply Nat.ModEq.gcd_eq
  calc
    Q (n+d) ≡ Q (n+d) + w [MOD w] := by simp [Nat.ModEq, Nat.add_mod]
    _ ≡ B ^ d * Q n [MOD w] := by rw [he n]
    _ ≡ Q n [MOD w] := by simpa only [Nat.one_mul] using hperiod.mul_right (Q n)

set_option maxRecDepth 500000 in
theorem first_distance_period (d : ℕ) :
    Function.Periodic (fun n => Nat.gcd (firstQuotient n) (firstQuotient (n+d))) d := by
  exact (quotient_distance_period (A := 740 * 10 ^ 136) (B := 10 ^ 199) (D := 2391)
    (Q := firstQuotient) (by positivity) (by decide)
    (quotient_identity (by decide +kernel) (by decide +kernel)) (by decide +kernel) d).choose_spec.2.2

set_option maxRecDepth 500000 in
theorem second_distance_period (d : ℕ) :
    Function.Periodic (fun n => Nat.gcd (secondQuotient n) (secondQuotient (n+d))) d := by
  exact (quotient_distance_period (A := 35730 * 10 ^ 12460) (B := 10 ^ 83338) (D := 83339)
    (Q := secondQuotient) (by positivity) (by decide)
    (quotient_identity (by decide +kernel) (by decide +kernel)) (by decide +kernel) d).choose_spec.2.2

end W9061570.CompositeWindows
