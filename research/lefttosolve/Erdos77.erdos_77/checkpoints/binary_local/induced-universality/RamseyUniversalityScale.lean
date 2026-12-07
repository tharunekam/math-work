prelude
import RamseyUniversalityInduced

namespace Erdos77Universality

/-- An upper bound on the base-two logarithm of the finite 17-vertex
universality threshold when floor(log₂ k)=b. -/
def thresholdBits (b : Nat) := (5+(b+1)*17)*((b+1)*2)

theorem dyadic_threshold (b : Nat) (hb : 15≤b) : 3*(thresholdBits b+1)≤2^b := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hb
  clear hb
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have grow : 3*(thresholdBits (15+(n+1))+1)≤2*(3*(thresholdBits (15+n)+1)) := by
      simp only [thresholdBits,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc]
      omega
    have pw : 2*(2^(15+n))=2^(15+(n+1)) := by
      rw [show 15+(n+1)=(15+n)+1 by omega,Nat.pow_succ,Nat.mul_comm]
    exact Nat.le_trans grow (pw ▸ Nat.mul_le_mul_left 2 ih)

theorem threshold_lt_third (k : Nat) (hk : 32768≤k) : thresholdBits k.log2<k/3 := by
  have hn : k≠0 := by omega
  have b : 15≤k.log2 := (Nat.le_log2 hn).mpr hk
  have e := Nat.le_trans (dyadic_threshold _ b) (Nat.log2_self_le hn)
  omega

theorem seventeen_threshold (b : Nat) :
    (17*(2^(b+1))^17)^((b+1)*2)≤2^thresholdBits b := by
  have base : 17*(2^(b+1))^17≤2^(5+(b+1)*17) := by
    rw [Nat.pow_add 2 5 ((b+1)*17),Nat.pow_mul]
    exact Nat.mul_le_mul_right _ (by decide : 17≤2^5)
  simpa only [thresholdBits,Nat.pow_mul] using Nat.pow_le_pow_left base ((b+1)*2)

/-- Every prescribed graph on exactly 17 labeled vertices occurs, with exact
edge and nonedge colors, when the clique caps and the order meet these bounds.
In particular the specified 17-vertex Paley graph occurs. -/
theorem induced_seventeen {V : Type} (R : V → V → Bool) (H : Fin 17 → Fin 17 → Bool)
    (k : Nat) (hk : 32768≤k) (S : List V) (uniq : S.Nodup)
    (cap : ∀ c L, Mono R c S L → L.length≤k) (large : 2^(k/3)≤S.length+1) :
    Induced R H S := by
  let b := k.log2
  let C := 2^(b+1)
  have hn : k≠0 := by omega
  have bound : k<C := (Nat.log2_lt hn).mp (Nat.lt_succ_self _)
  have cpos : 0<C := Nat.pow_pos (by decide)
  have root : (17*C^17)^((b+1)*2)≤2^(thresholdBits b) := seventeen_threshold b
  have expo := Nat.pow_lt_pow_right (by decide : 1<2) (threshold_lt_third k hk)
  have gap : k*k<2^((b+1)*2) := by
    rw [Nat.pow_mul,Nat.pow_two]
    exact Nat.mul_lt_mul_of_lt_of_lt bound bound
  exact induced R H k C ((b+1)*2) (by decide) cpos bound (Nat.le_trans (by decide : 17≤32768) (Nat.le_trans hk (Nat.le_of_lt bound))) S uniq cap
    (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt root expo) large)) gap

end Erdos77Universality
#print axioms Erdos77Universality.dyadic_threshold
#print axioms Erdos77Universality.threshold_lt_third
#print axioms Erdos77Universality.seventeen_threshold
#print axioms Erdos77Universality.induced_seventeen
