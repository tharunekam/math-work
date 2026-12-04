import QueueDeathFlux

noncomputable section
namespace WastlundQueueDeathReference
open WastlundQueueDeathFlux WastlundQueueOccupationRow

/-- Complex contribution relative to the actual path on which no death occurred. -/
def Q (m n k : ℕ) (z : ℂ) (j d : ℕ) : ℂ := mass m n k z j d / mass m n k z j 0

theorem reference_ne {m n k : ℕ} {z : ℂ} (hk : 0 < k) (hm : k < m) (hn : k ≤ n)
    (hz : ‖z‖ < ((m:ℝ)*n)/k) (j : ℕ) (hj : j ≤ k) : mass m n k z j 0 ≠ 0 := by
  induction j with
  | zero => simp [mass,stages]
  | succ i ih =>
    have h := noDeath m n k i z hk hm.le hn hj hz
    have hsurv : ((m-(i+1):ℕ):ℂ) ≠ 0 := by exact_mod_cast (show m-(i+1) ≠ 0 by omega)
    intro he
    rw [he,mul_zero] at h
    exact (mul_ne_zero hsurv (ih (by omega))) h.symm

theorem base {m n k : ℕ} {z : ℂ} (hk : 0 < k) (hm : k < m) (hn : k ≤ n)
    (hz : ‖z‖ < ((m:ℝ)*n)/k) (j : ℕ) (hj : j ≤ k) : Q m n k z j 0=1 :=
  div_self (reference_ne hk hm hn hz j hj)

theorem recover {m n k : ℕ} {z : ℂ} (hk : 0 < k) (hm : k < m) (hn : k ≤ n)
    (hz : ‖z‖ < ((m:ℝ)*n)/k) (j d : ℕ) (hj : j ≤ k) :
    Q m n k z j d * mass m n k z j 0=mass m n k z j d :=
  div_mul_cancel₀ _ (reference_ne hk hm hn hz j hj)

theorem flux {m n k i d : ℕ} {z : ℂ} (hk : 0 < k) (hm : k < m) (hn : k ≤ n)
    (hj : i+1 ≤ k) (hd : d+1 ≤ i+1) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    (((m-(d+1):ℕ):ℂ)-((i-d:ℕ):ℂ)*price n k (i+1) z)*Q m n k z (i+1) (d+1) =
      ((m:ℂ)-((i:ℂ)+1)*price n k (i+1) z)*Q m n k z i (d+1)+
      (((i-d:ℕ):ℂ)+1)*Q m n k z (i+1) d := by
  have h := deathFlux hk hm.le hn hj hd hz
  have hr := noDeath m n k i z hk hm.le hn hj hz
  have he : (((m:ℂ)-((i:ℂ)+1)*price n k (i+1) z)*Q m n k z i (d+1))*
      mass m n k z (i+1) 0 = ((m-(i+1):ℕ):ℂ)*mass m n k z i (d+1) := by
    calc
      _ = Q m n k z i (d+1)*(((m:ℂ)-((i:ℂ)+1)*price n k (i+1) z)*mass m n k z (i+1) 0) := by ring
      _ = _ := by
        rw [hr, mul_left_comm, recover hk hm hn hz i (d+1) (by omega)]
  apply mul_right_cancel₀ (reference_ne hk hm hn hz (i+1) hj)
  rw [add_mul,he,mul_assoc,mul_assoc, recover hk hm hn hz (i+1) (d+1) hj,
    recover hk hm hn hz (i+1) d hj]
  exact h

end WastlundQueueDeathReference
