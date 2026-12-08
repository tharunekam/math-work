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

end SierpinskiCompositeResidual
