import RamseyMesoscopic
import RamseyPascalEnvelopeAlgebra

namespace Erdos77Mesoscopic

open SimpleGraph

/-- A bivariate bound for the true Ramsey numbers, relative to a single
diagonal value. Off-diagonal entries on either boundary receive their
own strip coefficient. -/
theorem ramsey_pascal_envelope (n a b : ℕ) :
    classicalRamsey (n+1+a) (n+1+b) + (a+b).choose a * diagonalRamsey (n+1) ≤
      ((n+a+b).choose a + (n+a+b).choose b) * diagonalRamsey (n+1) := by
  apply sharp_pascal_envelope (fun x y => classicalRamsey (n+1+x) (n+1+y)) n (diagonalRamsey (n+1))
  · intro x
    rw [Nat.add_zero, ramsey_transpose, ← Nat.choose_symm_add]
    exact mixed_strip n x
  · intro y
    rw [Nat.add_zero, ← Nat.choose_symm_add]
    exact mixed_strip n y
  · intro x y
    exact pascal (by omega) (by omega)

/-- On the diagonal the exact coefficient becomes twice one binomial
minus the central overlap. -/
theorem diagonal_sharp_envelope (n d : ℕ) :
    diagonalRamsey (n+1+d) ≤
      (2*(n+d+d).choose d - (d+d).choose d) * diagonalRamsey (n+1) := by
  have h := ramsey_pascal_envelope n d d
  change diagonalRamsey (n+1+d) + (d+d).choose d * diagonalRamsey (n+1) ≤ _ at h
  rw [Nat.sub_mul, Nat.mul_assoc]
  rw [Nat.add_mul] at h
  omega

end Erdos77Mesoscopic

#print axioms Erdos77Mesoscopic.ramsey_pascal_envelope
#print axioms Erdos77Mesoscopic.diagonal_sharp_envelope
