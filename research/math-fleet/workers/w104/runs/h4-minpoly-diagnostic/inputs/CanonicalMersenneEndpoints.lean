import FleetResearch.W23.A401119.Subfield
import FleetResearch.W23.A401119.Inverse
import FleetResearch.W23.A401119.Orbit
import FleetResearch.W23.A401119.WitnessLift

namespace MathFleet.W104.Mersenne

open MathFleet.W23.A401119 OMA.S_oeis_a401119

/-- The run of length one is a linear Frobenius monomial, in every rotation. -/
theorem canonical_run_one {n j : ℕ} (hn : n ≠ 0) :
    diffUnif n (2 ^ j) = 2 ^ n := by
  simpa using (diffUnif_frobenius n 1 j).trans (diffUnif_linear n hn)

/-- The run of length two has a factor of three in every even dimension. -/
theorem canonical_run_two_nonunit {n : ℕ} (he : Even n) :
    Nat.gcd (2 ^ 2 - 1) (2 ^ n - 1) ≠ 1 := by
  change Nat.gcd 3 (2 ^ n - 1) ≠ 1
  intro h
  have hd := Nat.dvd_gcd (dvd_refl 3) (three_dvd_mersenne_of_even he)
  rw [h] at hd
  exact (by decide : ¬ 3 ∣ 1) hd

/-- Doubling the run with one missing bit gives the canonical inverse exponent. -/
theorem canonical_run_last {n k : ℕ} (hn : 2 ≤ n) (he : Even n) (hk : k + 1 = n) :
    Nat.Coprime (2 ^ k - 1) (2 ^ n - 1) ∧ diffUnif n (2 ^ k - 1) = 4 := by
  have hp : 2 ^ n = 2 ^ k * 2 := by rw [← hk, pow_succ]
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hd : 2 ^ 1 * (2 ^ k - 1) = 2 ^ n - 2 := by
    rw [pow_one, Nat.mul_comm 2, hp]
    omega
  constructor
  · have hc : Nat.Coprime (2 ^ 1 * (2 ^ k - 1)) (2 ^ n - 1) := by
      rw [hd]
      exact inverse_exponent_gcd hn
    exact (Nat.coprime_mul_iff_left.mp hc).2
  · have hu := diffUnif_frobenius n (2 ^ k - 1) 1
    rw [hd] at hu
    exact hu.symm.trans (diffUnif_inverse hn he)

/-- Both registered rotation relations preserve admissibility. -/
theorem canonical_coprime_iff_of_rotation_or_inverse {n d r j : ℕ} (hn : 0 < n)
    (h : d = (2 ^ j * r) % (2 ^ n - 1) ∨ (d * r) % (2 ^ n - 1) = 2 ^ j) :
    Nat.Coprime d (2 ^ n - 1) ↔ Nat.Coprime r (2 ^ n - 1) := by
  have hp := (two_coprime_mersenne hn).pow_left j
  rcases h with h | h
  · rw [h]
    change Nat.gcd _ _ = 1 ↔ _
    rw [(Nat.mod_modEq (2 ^ j * r) (2 ^ n - 1)).gcd_eq]
    exact ⟨fun hc => (Nat.coprime_mul_iff_left.mp hc).2,
      fun hc => Nat.coprime_mul_iff_left.mpr ⟨hp, hc⟩⟩
  · have hg := (Nat.mod_modEq (d * r) (2 ^ n - 1)).gcd_eq
    rw [h] at hg
    have hboth : Nat.Coprime (d * r) (2 ^ n - 1) := hg.symm.trans hp
    have hh := Nat.coprime_mul_iff_left.mp hboth
    exact ⟨fun _ => hh.2, fun _ => hh.1⟩

/-- Combine the two endpoint computations, the length-two nonunit test and the
six-input estimate for the interior lengths. The finite set is exactly the one
whose Frobenius orbits appear in the registered definition of A401119. -/
theorem registered_run_cases {n k d j : ℕ} (hn : 2 ≤ n) (he : Even n)
    (hk : 1 ≤ k) (hkn : k < n) (hd : d ∈ Finset.Icc 1 (2 ^ n - 2)) (hj : j < n)
    (hrot : d = (2 ^ j * (2 ^ k - 1)) % (2 ^ n - 1) ∨
      (d * (2 ^ k - 1)) % (2 ^ n - 1) = 2 ^ j)
    (hsix : 3 ≤ k → k + 2 ≤ n → 6 ≤ diffUnif n (2 ^ k - 1)) :
    d ∈ (Finset.Icc 1 (2 ^ n - 2)).filter
      (fun e => Nat.gcd e (2 ^ n - 1) = 1 ∧ diffUnif n e = 4) ↔ k + 1 = n := by
  classical
  have hp : 2 ≤ 2 ^ k := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hdpos := (Finset.mem_Icc.mp hd).1
  have hun := diffUnif_eq_of_frobenius_or_inverse_residue (by omega : 2 ≤ n)
    (by omega : d ≠ 0) (by omega : 2 ^ k - 1 ≠ 0) hj hrot
  have hco := canonical_coprime_iff_of_rotation_or_inverse (by omega : 0 < n) hrot
  rw [Finset.mem_filter, and_iff_right hd, hun]
  change (Nat.Coprime d (2 ^ n - 1) ∧ _) ↔ _
  rw [hco]
  constructor
  · rintro ⟨hc, hu⟩
    by_contra hne
    by_cases h1 : k = 1
    · subst k
      change diffUnif n 1 = 4 at hu
      rw [diffUnif_linear n (by omega)] at hu
      have h4 : 4 ≤ n := by
        obtain ⟨u, hu⟩ := he
        omega
      have h16 : 16 ≤ 2 ^ n := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) h4
      omega
    by_cases h2 : k = 2
    · subst k
      exact canonical_run_two_nonunit he hc
    have h6 := hsix (by omega) (by omega)
    omega
  · exact canonical_run_last (by omega) he

#print axioms canonical_run_one
#print axioms canonical_run_two_nonunit
#print axioms canonical_run_last
#print axioms canonical_coprime_iff_of_rotation_or_inverse
#print axioms registered_run_cases

end MathFleet.W104.Mersenne
