prelude
import Init.Data.Nat.Sqrt.Lemmas
import Init.Data.Nat.Log2
import Init.Omega

namespace DenseSidon.MixedRadix

/-- The least positive height covering the binary length of a label at exponent 8/21. -/
def primeHeight (p : Nat) : Nat := Nat.sqrt ((21*(p.log2+1)-1)/8) + 1

theorem primeHeight_pos (p : Nat) : 0 < primeHeight p := by
  unfold primeHeight
  omega

theorem primeHeight_covers (p : Nat) : p^21 ≤ 2^(8*(primeHeight p*primeHeight p)) := by
  have hs := Nat.lt_succ_sqrt ((21*(p.log2+1)-1)/8)
  change (21*(p.log2+1)-1)/8 < primeHeight p * primeHeight p at hs
  have he : (p.log2+1)*21 ≤ 8*(primeHeight p*primeHeight p) := by omega
  have hp := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_log2_self (n := p))) 21
  rw [← Nat.pow_mul] at hp
  exact Nat.le_trans hp (Nat.pow_le_pow_right (by decide : 0<2) he)

theorem primeHeight_le {p L k : Nat} (hp : p ≠ 0) (hl : p < 2^L) (hk : 21*L ≤ 8*(k*k)) :
    primeHeight p ≤ k := by
  have hlog := (Nat.log2_lt hp).2 hl
  let t := (21*(p.log2+1)-1)/8
  have small : t < k*k := by dsimp [t]; omega
  have sqrtbound := Nat.sqrt_le t
  by_cases same : k ≤ Nat.sqrt t
  · have bad := Nat.le_trans (Nat.mul_le_mul same same) sqrtbound
    omega
  · change Nat.sqrt t + 1 ≤ k
    omega

/-- An elementary interval estimate. A loss of 4k binary digits in the prime count still
    yields the 3/8 density estimate throughout the next entire interval. -/
theorem stage_exponent (k : Nat) (hk : 1100 ≤ k) :
    3*((k+1)*(k+1)+3*(k+1)) ≤ 8*((8*(k*k))/21-4*k) := by
  have square := Nat.mul_le_mul_right k hk
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
  omega

theorem stage_density {N M k : Nat} (hk : 1100 ≤ k)
    (upper : N ≤ 2^((k+1)*(k+1)+3*(k+1)))
    (lower : 2^((8*(k*k))/21-4*k) ≤ M) : N^3 ≤ M^8 := by
  have left := Nat.pow_le_pow_left upper 3
  have right := Nat.pow_le_pow_left lower 8
  rw [←Nat.pow_mul] at left right
  have center := stage_exponent k hk
  exact Nat.le_trans left (Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) (by omega)) right)

end DenseSidon.MixedRadix
#print axioms DenseSidon.MixedRadix.primeHeight_covers
#print axioms DenseSidon.MixedRadix.primeHeight_le
#print axioms DenseSidon.MixedRadix.stage_density
