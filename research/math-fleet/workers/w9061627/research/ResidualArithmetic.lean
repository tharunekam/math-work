import OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H2_R2
import Mathlib

namespace SierpinskiCompositeResidual

/-- The three registered congruences have a single exact arithmetic parameter. -/
theorem residue_16380 {p : ℕ} (h180 : p % 180 = 1) (h7 : p % 7 = 1)
    (h13 : p % 13 = 1) : p % 16380 = 1 := by
  have h1260 : p ≡ 1 [MOD 1260] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : (180 : ℕ).Coprime 7)).mp ⟨h180, h7⟩
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : (1260 : ℕ).Coprime 13)).mp
    ⟨h1260, h13⟩

theorem canonical_parameter {p : ℕ} (h180 : p % 180 = 1) (h7 : p % 7 = 1)
    (h13 : p % 13 = 1) : p = 16380 * (p / 16380) + 1 := by
  have hmod := residue_16380 h180 h7 h13
  omega

open SierpinskiEgyptianFractionConjecture

/-- A type I identity valid on the entire progression 35701 modulo 40530. -/
theorem factor193_family (t : ℕ) : HasSierpinskiDecomposition (40530 * t + 35701) := by
  let a := (1351 : ℕ)
  let b := 11339 * t + 9988
  let c := t + 1
  let p := 40530 * t + 35701
  change HasSierpinskiDecomposition p
  apply OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1.decomposition_of_identity
    (x := a * b * 6 * p) (y := a * c * 6) (z := b * c * 6)
    (by dsimp [p]; positivity) (by dsimp [a, b, p]; positivity)
    (by dsimp [a, c]; positivity) (by dsimp [b, c]; positivity)
  dsimp [a, b, c, p]
  ring

/-- The registered composite numerator cannot contain the prime 193 in a counterexample. -/
theorem of_factor193 {p : ℕ} (h210 : p % 210 = 1) (hd : 193 ∣ (p + 4) / 5) :
    HasSierpinskiDecomposition p := by
  have h5 : p % 5 = 1 := by
    rw [← Nat.mod_mod_of_dvd p (by decide : 5 ∣ 210), h210]
  obtain ⟨k, hk⟩ := hd
  have he : p + 4 = 193 * (5 * k) := by omega
  have htail : (p + 4) % 193 = 0 :=
    Nat.mod_eq_zero_of_dvd (show 193 ∣ p + 4 from ⟨5 * k, he⟩)
  have h193 : p ≡ 35701 [MOD 193] := by
    change p % 193 = 189
    omega
  have h210' : p ≡ 35701 [MOD 210] := h210
  have hcode : p % 40530 = 35701 :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : (210 : ℕ).Coprime 193)).mp ⟨h210', h193⟩
  have hp : p = 40530 * (p / 40530) + 35701 := by omega
  rw [hp]
  exact factor193_family _

end SierpinskiCompositeResidual
