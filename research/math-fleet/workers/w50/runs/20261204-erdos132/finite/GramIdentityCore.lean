import AnchorAreaCore

namespace Erdos132.GramIdentities

structure Test where
  modulus : ℝ → ℝ
  subject : ℝ → ℝ
  zero : Bool

def Good (t : Test) : Prop :=
  ∀ x : ℝ, t.modulus x=0 → if t.zero then t.subject x=0 else t.subject x≠0

theorem at_root {multiplier subject modulus quotient : ℝ} (nz : multiplier≠0)
    (root : modulus=0) (equation : multiplier*subject=modulus*quotient) : subject=0 := by
  rw [root,zero_mul] at equation
  exact (mul_eq_zero.mp equation).resolve_left nz

end Erdos132.GramIdentities
#print axioms Erdos132.GramIdentities.at_root
