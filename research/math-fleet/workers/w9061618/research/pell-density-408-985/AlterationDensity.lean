prelude
import DyadicPrimeSupply

namespace DenseSidon.MixedRadix

/-- Even after summing over both height indices, the deletion estimate is
exponentially smaller than the lower bound for the number of labels. -/
theorem total_deletion_room (k : Nat) (hk : 10000000≤k) :
    (k+1)*(k+1)*2^(239*(k*k)/577+2) ≤ 2^((408*(k*k))/985-4*k-2) := by
  have sq := Nat.mul_le_mul_right k hk
  have wk : k+1 ≤ 2^k := Nat.lt_two_pow_self
  have w2 := Nat.mul_le_mul wk wk
  rw [←Nat.pow_add] at w2
  have base := Nat.mul_le_mul_right (2^(239*(k*k)/577+2)) w2
  rw [←Nat.pow_add] at base
  exact Nat.le_trans base (Nat.pow_le_pow_right (by decide) (by omega))

set_option exponentiation.threshold 600 in
/-- Pass from all dyadic primes to surviving labels at exponent 408/985, after
discarding the fixed initial range and the two-dimensional deletion table. -/
theorem altered_prime_supply {M count D k : Nat} (hk : 10000000≤k) (L : Nat)
    (hL : L=408*(k*k)/985) (est : 2^(L-1) ≤ (L-1)*count+L)
    (total : count≤M+D+2^500) (deletions : D≤(k+1)*(k+1)*2^(239*(k*k)/577+2)) :
    2^(L-4*k) ≤ M := by
  let t:=L-4*k
  have sq := Nat.mul_le_mul_right k hk
  have large : 502≤t := by dsimp [t]; omega
  have room := Nat.le_trans deletions (total_deletion_room k hk)
  rw [←hL] at room
  have powerroom : 2^(t-2) ≤ 2^t := Nat.pow_le_pow_right (by decide) (by omega)
  have cutoff : 2^500 ≤ 2^t := Nat.pow_le_pow_right (by decide) (by omega)
  have nz : 0<2^t := Nat.pow_pos (by decide)
  have kb : k ≤ 2^k := Nat.le_of_lt Nat.lt_two_pow_self
  have s := Nat.mul_le_mul kb kb
  rw [←Nat.pow_add] at s
  have Lbound : L≤2^(k+k) := by omega
  by_cases bad : M<2^t
  · have dsmall : D≤2^t := Nat.le_trans room powerroom
    have many : count≤3*2^t := by omega
    have product := Nat.mul_le_mul (show L-1≤L by omega) many
    have re : L*(3*2^t)+L=L*(3*2^t+1) := by rw [Nat.mul_succ]
    have cap := Nat.mul_le_mul Lbound (show 3*2^t+1≤4*2^t by omega)
    have big : 2^(L-1) ≤ 2^(k+k)*(4*2^t) :=
      Nat.le_trans est (Nat.le_trans (Nat.add_le_add_right product L) (re ▸ cap))
    have id : 2^(k+k)*(4*2^t) = 2^(k+k+2+t) := by
      rw [Nat.pow_add 2 (k+k+2) t,Nat.pow_add 2 (k+k) 2,Nat.mul_assoc]
    rw [id] at big
    have exponent : k+k+2+t<L-1 := by dsimp [t] at *; omega
    have strict := Nat.pow_lt_pow_right (by decide : 1<2) exponent
    exact False.elim ((Nat.not_lt_of_ge big) strict)
  · exact Nat.le_of_not_gt bad

theorem altered_stage_density {k M N : Nat} (hk : 10000000≤k)
    (upper : N ≤ stageCutoff (k+1)) (lower : 2^(408*(k*k)/985-4*k) ≤ M) :
    N^9 ≤ M^22 := by
  have sq := Nat.mul_le_mul_right k hk
  have ex : ((k+1)*(k+1)+3*(k+1))*9 ≤ (408*(k*k)/985-4*k)*22 := by
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega
  have left := Nat.pow_le_pow_left upper 9
  have right := Nat.pow_le_pow_left lower 22
  unfold stageCutoff at left
  rw [←Nat.pow_mul] at left right
  exact Nat.le_trans left (Nat.le_trans (Nat.pow_le_pow_right (by decide) ex) right)

theorem density_through_eleven {N M k : Nat} (hN : 0<N) (hk : 2<k) (h11 : k≤11)
    (density : N^9 ≤ M^22) : N^(k-2) ≤ M^(2*k) := by
  have hM : 0<M := by
    have hp : 0<N^9 := Nat.pow_pos hN
    cases M with
    | zero => simp at density; omega
    | succ m => omega
  have raised := Nat.pow_le_pow_left density (k-2)
  rw [←Nat.pow_mul,←Nat.pow_mul] at raised
  have final := Nat.le_trans raised (Nat.pow_le_pow_right hM (show 22*(k-2)≤(2*k)*9 by omega))
  by_cases wrong : M^(2*k) < N^(k-2)
  · have bottom := Nat.pow_lt_pow_left wrong (by decide : 9≠0)
    rw [←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm (k-2) 9] at bottom
    omega
  · omega

end DenseSidon.MixedRadix
#print axioms DenseSidon.MixedRadix.total_deletion_room
#print axioms DenseSidon.MixedRadix.altered_prime_supply
#print axioms DenseSidon.MixedRadix.altered_stage_density
#print axioms DenseSidon.MixedRadix.density_through_eleven
