import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R2
import Mathlib.NumberTheory.Padics.PadicNorm

open WeierstrassCurve WeierstrassCurve.Affine

namespace BSDQuartic

def baseCurve (n : ℕ) : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, -(n : ℚ)^2, 0⟩

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

def xNorm {n : ℕ} : (baseCurve n).Point → ℚ
  | .zero => 0
  | .some x _ _ => padicNorm 2 x

end BSDQuartic
