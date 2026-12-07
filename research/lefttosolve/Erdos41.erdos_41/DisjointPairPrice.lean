module
prelude
public import Init.Omega
public import Init.Data.Nat.Lemmas

@[expose] public section
namespace Erdos41.DisjointPairPrice

/-- A disjoint reflected matching of excessive size forces a strict integer cubic-count deficit. -/
theorem small (k c W p : Nat) (positive : 0<W) (budget : k*c≤2*W)
    (rich : 8*p*W^2<k^3) : p*c^3<W := by
  have cube : k^3*c^3≤8*W^3 := by
    simpa only [Nat.mul_pow] using Nat.pow_le_pow_left budget 3
  by_cases target : p*c^3<W
  · exact target
  · have reverse : W≤p*c^3 := by omega
    have lo := Nat.mul_lt_mul_of_pos_right rich positive
    have up : k^3*W ≤ 8*p*W^2*W := calc
      k^3*W ≤ k^3*(p*c^3) := Nat.mul_le_mul_left _ reverse
      _ = p*(k^3*c^3) := Nat.mul_left_comm _ _ _
      _ ≤ p*(8*W^3) := Nat.mul_le_mul_left p cube
      _ = 8*p*W^2*W := by
        rw [show W^3=W^2*W from Nat.pow_succ W 2]
        exact (Nat.mul_left_comm _ _ _).trans ((Nat.mul_assoc _ _ _).symm.trans (Nat.mul_assoc _ _ _).symm)
    omega

end Erdos41.DisjointPairPrice
#print axioms Erdos41.DisjointPairPrice.small
