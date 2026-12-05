import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Erdos132.AnchorArea

def polynomial (r s t : ℝ) := 2*(r*s+r*t+s*t)-(r^2+s^2+t^2)

structure Model where
  modulus : ℝ → ℝ
  sideA : ℝ → ℝ
  sideB : ℝ → ℝ
  sideC : ℝ → ℝ

def Good (e : Model) : Prop :=
  ∀ x : ℝ, e.modulus x=0 → polynomial (e.sideA x) (e.sideB x) (e.sideC x) ≠ 0

theorem bezout {area modulus inverse correction : ℝ} (root : modulus=0)
    (identity : inverse*area+correction*modulus=1) : area≠0 := by
  intro zero
  rw [root,zero] at identity
  norm_num at identity

end Erdos132.AnchorArea
#print axioms Erdos132.AnchorArea.bezout
