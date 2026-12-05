import Init

namespace AdjacentMoments.SmallMoving

def elementary : Nat → List Nat → Nat
  | 0, _ => 1
  | _+1, [] => 0
  | k+1, a::xs => elementary (k+1) xs+a*elementary k xs

def sevenWeights (x y : Nat) : List Nat :=
  [0,2,3,5+x,7+x,11+x+y,12+x+y].map (fun e=>2^(e%4))

/-- The final sixteen simultaneous residue tests after the homogeneous
    degree-seven gap restrictions; dyadic weights have period four mod 3 and 5. -/
theorem seven_residues (x y : Fin 4) :
    elementary 2 (sevenWeights x.val y.val)%3≠0 ∨
    elementary 4 (sevenWeights x.val y.val)%5≠0 := by
  exact (by decide : ∀ a b : Fin 4, elementary 2 (sevenWeights a.val b.val)%3≠0 ∨
    elementary 4 (sevenWeights a.val b.val)%5≠0) x y

theorem pow_four_mod_three (e : Nat) : 2^(e+4)%3=2^e%3 := by
  rw [Nat.pow_add,Nat.mul_mod]
  simp

theorem pow_four_mod_five (e : Nat) : 2^(e+4)%5=2^e%5 := by
  rw [Nat.pow_add,Nat.mul_mod]
  simp

#print axioms seven_residues
#print axioms pow_four_mod_three
#print axioms pow_four_mod_five
end AdjacentMoments.SmallMoving
