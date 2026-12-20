prelude
import PrimeHeight

namespace DenseSidon.MixedRadix

/-- Height with the larger label exponent used after collision deletions. -/
def alteredHeight (p : Nat) : Nat := Nat.sqrt ((985*(p.log2+1)-1)/408)+1

theorem alteredHeight_spec {p : Nat} (hp : p≠0) :
    0<alteredHeight p ∧
    2^(408*((alteredHeight p-1)*(alteredHeight p-1))/985-1) ≤ p ∧
    p ≤ 2^(408*(alteredHeight p*alteredHeight p)/985) := by
  let t := (985*(p.log2+1)-1)/408
  have low := Nat.sqrt_le t
  have high := Nat.lt_succ_sqrt t
  have id : alteredHeight p=Nat.sqrt t+1 := rfl
  rw [id,Nat.add_sub_cancel]
  have below : 408*(t.sqrt*t.sqrt)/985-1≤p.log2 := by dsimp [t] at *; omega
  have above : p.log2+1 ≤ 408*((t.sqrt+1)*(t.sqrt+1))/985 := by dsimp [t] at *; omega
  exact ⟨by omega,(Nat.le_log2 hp).1 below,
    Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self) (Nat.pow_le_pow_right (by decide) above)⟩

theorem alteredHeight_le {p k L : Nat} (hp : p≠0) (small : p<2^L) (bound : 985*L ≤ 408*(k*k)) :
    alteredHeight p ≤ k := by
  have lg := (Nat.log2_lt hp).2 small
  let t := (985*(p.log2+1)-1)/408
  have lt : t<k*k := by dsimp [t]; omega
  have sq := Nat.sqrt_le t
  by_cases bad : k≤t.sqrt
  · have contra := Nat.le_trans (Nat.mul_le_mul bad bad) sq
    omega
  · change t.sqrt+1 ≤ k; omega

theorem alteredHeight_large {p : Nat} (hp : 2^500≤p) : 32≤alteredHeight p := by
  have nz : p≠0 := by omega
  have upper := (alteredHeight_spec nz).2.2
  have log : 500≤p.log2 := (Nat.le_log2 nz).2 hp
  by_cases small : alteredHeight p≤31
  · have bound := Nat.mul_le_mul small small
    have scale : 408*(alteredHeight p*alteredHeight p)/985 < 500 := by omega
    have bad := Nat.pow_lt_pow_right (by decide : 1<2) scale
    omega
  · omega

theorem altered_modulus_lt {p j q : Nat} (hp : 2^50≤p) (active : j<alteredHeight p)
    (limit : q≤2^(2*j+2)) : q<p := by
  have nz : p≠0 := by omega
  have lg := (Nat.le_log2 nz).2 hp
  let k := (p.log2-1)/2
  have hk : 24≤k := by dsimp [k]; omega
  have sq := Nat.mul_le_mul_right k hk
  have bound : 985*(p.log2+1)≤408*(k*k) := by dsimp [k] at *; omega
  have h := alteredHeight_le nz Nat.lt_log2_self bound
  have ex : 2*j+2<p.log2 := by dsimp [k] at h; omega
  exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt limit (Nat.pow_lt_pow_right (by decide) ex))
    (Nat.log2_self_le nz)

end DenseSidon.MixedRadix
#print axioms DenseSidon.MixedRadix.alteredHeight_spec
#print axioms DenseSidon.MixedRadix.alteredHeight_le
#print axioms DenseSidon.MixedRadix.alteredHeight_large
#print axioms DenseSidon.MixedRadix.altered_modulus_lt
