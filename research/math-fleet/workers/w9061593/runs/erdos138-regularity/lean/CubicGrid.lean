import Mathlib

namespace E138Regularity.Straightening

/-- An index is represented by its residue modulo the Dirichlet multiplier,
its position in a block, and its block number. The first two digits are bounded. -/
theorem block_coordinates {L r W j : ℕ} (hr : 0 < r) (hW : 0 < W) (hj : j < L) :
    ∃! z : ℕ × ℕ × ℕ,
      z.1 < (L-1)/(r*W)+1 ∧ z.2.1 < r ∧ z.2.2 < W ∧
      j = z.2.1 + r * (z.2.2 + W * z.1) := by
  let t := j % r
  let u := (j/r) % W
  let b := (j/r) / W
  have ht : t < r := Nat.mod_lt _ hr
  have hu : u < W := Nat.mod_lt _ hW
  have hb : b < (L-1)/(r*W)+1 := by
    dsimp [b]
    rw [Nat.div_div_eq_div_mul]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : j ≤ L-1))
  have huq : u + W*b = j/r := Nat.mod_add_div (j/r) W
  have hjq : t + r*(j/r) = j := Nat.mod_add_div j r
  refine ⟨(b,t,u),⟨hb,ht,hu,by simpa only [huq] using hjq.symm⟩,?_⟩
  rintro ⟨b',t',u'⟩ ⟨_,ht',hu',eqn⟩
  dsimp only at ht' hu' eqn
  have ht0 : t = t' := by
    dsimp [t]
    rw [eqn]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht']
  have jq : j/r = u' + W*b' := by
    rw [eqn,Nat.add_mul_div_left _ _ hr,Nat.div_eq_of_lt ht',Nat.zero_add]
  have hu0 : u = u' := by
    dsimp [u]
    rw [jq]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu']
  have hb0 : b = b' := by
    dsimp [b]
    rw [jq,Nat.add_mul_div_left _ _ hW,Nat.div_eq_of_lt hu',Nat.zero_add]
  exact Prod.ext hb0.symm (Prod.ext ht0.symm hu0.symm)

/-- The number of residue classes of blocks is at most 2W+2 whenever
W is the integer part of the square root of the cyclic window length. -/
theorem blocks_card_bound {L r W : ℕ} (hW : 0 < W) (hrW : r ≤ W)
    (size : L < (W+1)^2) :
    ((L-1)/(r*W)+1)*r ≤ 2*W+2 := by
  have divbd : (L-1)/(r*W)*(r*W) ≤ L-1 := Nat.div_mul_le_self _ _
  have sq : (W+1)^2 = W*(W+2)+1 := by ring
  have lim : L-1 ≤ W*(W+2) := by omega
  have mulbd : ((L-1)/(r*W)*r)*W ≤ (W+2)*W := by
    rw [Nat.mul_assoc, Nat.mul_comm (W+2) W]
    exact divbd.trans lim
  have base : (L-1)/(r*W)*r ≤ W+2 := Nat.le_of_mul_le_mul_right mulbd hW
  rw [Nat.add_mul, one_mul]
  omega

end E138Regularity.Straightening
