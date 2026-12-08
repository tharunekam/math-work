prelude
import CollisionList

namespace DenseSidon.MixedRadix

/-- Relative heights of the low and high blocks in a nontrivial collision at 408/985. -/
theorem small_height_of_collision {X Y A B q : Nat} (modulus : 2^Y < q)
    (collision : q ≤ A*B) (ap : A ≤ 2^((408*X)/985)) (bp : B ≤ 2^((408*Y)/985)) :
    577*Y < 408*X := by
  have bound := Nat.lt_of_lt_of_le modulus (Nat.le_trans collision (Nat.mul_le_mul ap bp))
  rw [←Nat.pow_add] at bound
  by_cases le : ((408*X)/985)+((408*Y)/985) ≤ Y
  · have opp := Nat.pow_le_pow_right (by decide : 0<2) le
    omega
  · omega

/-- After clearing the two modulus denominators, the number of possible
signed witnesses is bounded by four times the squared product of the label caps. -/
theorem collisionList_volume (q r A B : Nat) (labels : List Nat) (hl : labels.length ≤ B) :
    (collisionList q r (A*B/q) (A/r) labels).length * (q*r) ≤ 4*((A*A)*(B*B)) := by
  have quot₁ := Nat.div_mul_le_self (A*B) q
  have quot₂ := Nat.div_mul_le_self A r
  have grouped := Nat.mul_le_mul (Nat.mul_le_mul quot₁ quot₂) hl
  have upper := Nat.mul_le_mul_left 4 grouped
  rw [collisionList_length]
  have four : (4:Nat)=2*2 := rfl
  simpa only [four,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using upper

/-- For each small height the number of candidate deletions has binary exponent
at most 239X/577+2, strictly below the supply exponent 408X/985. -/
theorem collisionList_size {q r A B X Y : Nat} (labels : List Nat) (hl : labels.length ≤ B)
    (low : 2^X ≤ q*r) (ratio : 577*Y < 408*X)
    (ap : A ≤ 2^((408*X)/985)) (bp : B ≤ 2^((408*Y)/985)) :
    (collisionList q r (A*B/q) (A/r) labels).length ≤ 2^(2+(239*X)/577) := by
  let count := (collisionList q r (A*B/q) (A/r) labels).length
  have vol := collisionList_volume q r A B labels hl
  have step := Nat.mul_le_mul_left count low
  have ab := Nat.mul_le_mul_left 4 (Nat.mul_le_mul (Nat.mul_le_mul ap ap) (Nat.mul_le_mul bp bp))
  have cap : 4*((2^((408*X)/985)*2^((408*X)/985))*(2^((408*Y)/985)*2^((408*Y)/985))) =
      2^(2+(((408*X)/985+(408*X)/985)+((408*Y)/985+(408*Y)/985))) := by
    simp only [Nat.pow_add]
  have maxexp : 2+(((408*X)/985+(408*X)/985)+((408*Y)/985+(408*Y)/985)) ≤ (2+(239*X)/577)+X := by omega
  have ceiling := Nat.pow_le_pow_right (by decide : 0<2) maxexp
  rw [←cap,Nat.pow_add] at ceiling
  have all : count*2^X ≤ 2^(2+(239*X)/577)*2^X :=
    Nat.le_trans step (Nat.le_trans vol (Nat.le_trans ab ceiling))
  exact Nat.le_of_mul_le_mul_right all (Nat.pow_pos (by decide : 0<2))

end DenseSidon.MixedRadix
#print axioms DenseSidon.MixedRadix.small_height_of_collision
#print axioms DenseSidon.MixedRadix.collisionList_volume
#print axioms DenseSidon.MixedRadix.collisionList_size
