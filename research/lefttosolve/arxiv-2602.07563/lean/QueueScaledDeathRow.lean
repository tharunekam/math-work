import QueueDeathPolynomial
import QueueTrueCenter
import QueueTerminalTranslation

noncomputable section
open scoped BigOperators
namespace WastlundQueueScaledDeathRow
open WastlundQueueDeathBinomial WastlundQueueOccupationRow WastlundQueueBinomialTranslation

def v (m n k : ℕ) (z : ℂ) (i d : ℕ) : ℂ := ((m:ℂ)/k)^d*q m n k z i d
def r (m n k : ℕ) (z : ℂ) (i : ℕ) := v m n k z i 1
def pivot (m n k j : ℕ) (z : ℂ) := (m:ℂ)-(j:ℂ)*price n k j z
def gamma (m n k j : ℕ) (z : ℂ) := (price n k j z-1)/pivot m n k j z
def forcing (m n k j : ℕ) (z : ℂ) := ((m:ℂ)/k)/pivot m n k j z

theorem base {m n k : ℕ} {z : ℂ} (hk : 0 < k) (hm : k < m) (hn : k ≤ n)
    (hz : ‖z‖ < ((m:ℝ)*n)/k) (j : ℕ) (hj : j ≤ k) : v m n k z j 0=1 := by
  simp [v,WastlundQueueDeathBinomial.base hk hm hn hz j hj]

theorem first_center {m n k : ℕ} {z : ℂ} (hk : 0 < k) (hm : k < m) (hn : k ≤ n)
    (hz : ‖z‖ < ((m:ℝ)*n)/k) (j : ℕ) (hj : j ≤ k) :
    tr (-r m n k z j) 1 (v m n k z j)=0 := by
  simp [tr,next,r,base hk hm hn hz j hj]

theorem pivot_ne {m n k i : ℕ} {z : ℂ} (hk : 0 < k) (hm : k < m) (hn : k ≤ n)
    (hi : i+1 ≤ k) (hz : ‖z‖ < ((m:ℝ)*n)/k) : pivot m n k (i+1) z ≠ 0 := by
  have hp := WastlundQueueDeathFlux.noDeath m n k i z hk hm.le hn hi hz
  have hnon : ((m-(i+1):ℕ):ℂ) ≠ 0 := by exact_mod_cast (show m-(i+1) ≠ 0 by omega)
  intro h
  simp only [pivot,Nat.cast_add,Nat.cast_one] at h
  rw [h,zero_mul] at hp
  exact (mul_ne_zero hnon (WastlundQueueDeathReference.reference_ne hk hm hn hz i (by omega))) hp.symm

theorem cleared {m n k i d : ℕ} {z : ℂ} (hk : 0 < k) (hm : k < m) (hn : k ≤ n)
    (hi : i+1 ≤ k) (hd : d+1 ≤ i+1) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    ((i:ℂ)+1)*(pivot m n k (i+1) z+((d:ℂ)+1)*(price n k (i+1) z-1))*v m n k z (i+1) (d+1) =
    pivot m n k (i+1) z*((i:ℂ)-(d:ℂ))*v m n k z i (d+1)+
      ((i:ℂ)+1)*((d:ℂ)+1)*((m:ℂ)/k)*v m n k z (i+1) d := by
  have eq := WastlundQueueDeathBinomial.row hk hm hn hi hd hz
  rw [Nat.cast_sub (by omega : d+1 ≤ m),Nat.cast_sub (by omega : d ≤ i)] at eq
  simp only [v,pivot,Nat.cast_add,Nat.cast_one,pow_succ] at eq ⊢
  linear_combination (((m:ℂ)/k)^d*((m:ℂ)/k))*eq

theorem flow {m n k i : ℕ} {z : ℂ} (hk : 0 < k) (hm : k < m) (hn : k ≤ n)
    (hi : i+1 ≤ k) (hz : ‖z‖ < ((m:ℝ)*n)/k) (d : ℕ) (hd : d ≤ i+1) :
    v m n k z (i+1) d + gamma m n k (i+1) z*((d:ℂ)*v m n k z (i+1) d) -
      forcing m n k (i+1) z * lower (v m n k z (i+1)) d =
    v m n k z i d - (1/((i:ℂ)+1))*((d:ℂ)*v m n k z i d) := by
  cases d with
  | zero => simp [lower,base hk hm hn hz (i+1) hi,base hk hm hn hz i (by omega)]
  | succ d =>
    have hc := cleared hk hm hn hi hd hz
    have hp := pivot_ne hk hm hn hi hz
    have hj : (i:ℂ)+1 ≠ 0 := by exact_mod_cast (show i+1 ≠ 0 by omega)
    simp only [gamma,forcing,lower,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    field_simp only [hp,hj]
    linear_combination hc

theorem polynomial_eq {m n k : ℕ} (hm : 0 < m) (hk : 0 < k) (z : ℂ) (i : ℕ) :
    WastlundQueueDeathPolynomial.polynomial m n k z 1 i =
    WastlundQueueTerminalTranslation.mark ((k:ℂ)/m) i (v m n k z i) := by
  unfold WastlundQueueDeathPolynomial.polynomial WastlundQueueTerminalTranslation.mark
  apply Finset.sum_congr rfl
  intro j _
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have e : ((k:ℂ)/m)*((m:ℂ)/k)=1 := by field_simp
  simp only [v,one_pow,mul_one]
  rw [show (i.choose j:ℂ)*((k:ℂ)/m)^j*(((m:ℂ)/k)^j*q m n k z i j)=
      (i.choose j:ℂ)*((((k:ℂ)/m)*((m:ℂ)/k))^j)*q m n k z i j by rw [mul_pow]; ring,
    e,one_pow,mul_one]

end WastlundQueueScaledDeathRow
