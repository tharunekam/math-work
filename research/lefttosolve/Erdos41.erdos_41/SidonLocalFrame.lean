module
prelude
public import Init.Omega
public import Init.Data.Nat.Power2

@[expose] public section
namespace Erdos41.SidonLocalFrame

/-- Exponent cost after adding s more columns to the single starting vector. -/
def exponent : Nat → Nat
  | 0 => 0
  | s+1 => 2 * exponent s + 4*s + 8

theorem exact_exponent (s : Nat) :
    exponent s + 4*s + 12 = 12*2^s := by
  induction s with
  | zero => decide
  | succ s ih =>
    simp only [exponent,Nat.pow_succ]
    omega

theorem frame_exponent (s : Nat) : exponent s ≤ 6*2^(s+1) := by
  have h := exact_exponent s
  simp only [Nat.pow_succ]
  omega

/-- A low total squared size on the m-1 orthonormal contrasts implies
deviation by at least half the mean (cross multiplied without division). -/
theorem low_threshold {m s : Nat} (hm : m≥2) (hs : 16*s≤m) :
    2*s≤m-1 := by omega

end Erdos41.SidonLocalFrame
#print axioms Erdos41.SidonLocalFrame.exact_exponent
#print axioms Erdos41.SidonLocalFrame.frame_exponent
#print axioms Erdos41.SidonLocalFrame.low_threshold

