prelude
import AlterationCount

namespace DenseSidon.MixedRadix

private theorem member_abs {z : Int} {n : Nat} (hz : z ∈ signedCoefficients n) :
    z.natAbs ≤ n := by
  induction n with
  | zero => cases hz
  | succ n ih =>
    simp only [signedCoefficients,List.mem_cons] at hz
    rcases hz with rfl | rfl | earlier
    · exact Nat.le_refl _
    · exact Nat.le_refl _
    · exact Nat.le_succ_of_le (ih earlier)

/-- All list entries, including the values that do not come from collisions,
are small enough for the large-prime divisor test. -/
theorem collisionList_magnitude {q r A B : Nat} {labels : List Nat}
    (bounds : ∀ d, d∈labels → d≤B) {s : Int}
    (mem : s∈collisionList q r (A*B/q) (A/r) labels) : s.natAbs ≤ 2*(A*B) := by
  obtain ⟨u,hu,rest⟩ := List.mem_flatMap.mp mem
  obtain ⟨v,hv,rest⟩ := List.mem_flatMap.mp rest
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp rest
  have ubd := Nat.mul_le_mul_right q (member_abs hu)
  have vbd := Nat.mul_le_mul_right r (member_abs hv)
  have x := Nat.le_trans ubd (Nat.div_mul_le_self (A*B) q)
  have y := Nat.le_trans vbd (Nat.div_mul_le_self A r)
  have z := Nat.mul_le_mul y (bounds d hd)
  have tot := Int.natAbs_add_le ((q:Int)*u) ((r:Int)*v*d)
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at tot
  rw [Nat.mul_comm q u.natAbs,Nat.mul_comm r v.natAbs] at tot
  omega

/-- Integer separation between the size of a witness and the product of two
large labels. The bound holds from height 32 onwards. -/
theorem large_prime_square {k Y A B : Nat} (hk : 32≤k)
    (ratio : 577*Y<408*(k*k)) (ap : A≤2^(408*(k*k)/985)) (bp : B≤2^(408*Y/985)) :
    2*(A*B) < (2^((408*((k-1)*(k-1)))/985-1))*(2^((408*((k-1)*(k-1)))/985-1)) := by
  have ab := Nat.mul_le_mul_left 2 (Nat.mul_le_mul ap bp)
  have id : 2*(2^(408*(k*k)/985)*2^(408*Y/985))=2^(1+(408*(k*k)/985+408*Y/985)) := by
    rw [Nat.pow_add 2 1 ((408*(k*k)/985)+(408*Y/985)),Nat.pow_add 2 (408*(k*k)/985) (408*Y/985)]
  rw [id] at ab
  rw [←Nat.pow_add]
  apply Nat.lt_of_le_of_lt ab
  apply Nat.pow_lt_pow_right (by decide)
  cases k with
  | zero => omega
  | succ n =>
    have sq := Nat.mul_le_mul_right n (show 31≤n by omega)
    simp only [Nat.succ_sub_one,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at *
    omega

end DenseSidon.MixedRadix
#print axioms DenseSidon.MixedRadix.collisionList_magnitude
#print axioms DenseSidon.MixedRadix.large_prime_square
