import QueueDeathReference

noncomputable section

namespace WastlundQueueDeathBinomial
open WastlundQueueDeathReference WastlundQueueDeathFlux WastlundQueueOccupationRow

/-- The literal binomial moments used in the uniform rectangular estimates. -/
def q (m n k : ℕ) (z : ℂ) (i d : ℕ) : ℂ :=
  Q m n k z i d / (i.choose d : ℂ)

theorem expansion (m n k : ℕ) (z : ℂ) (i d : ℕ) :
    (i.choose d : ℂ)*q m n k z i d=Q m n k z i d := by
  by_cases h : d ≤ i
  · have hp : (i.choose d : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h).ne'
    rw [q,mul_comm,div_mul_cancel₀ _ hp]
  · simp [q,Q,mass,h]

theorem base {m n k : ℕ} {z : ℂ} (hk : 0 < k) (hm : k < m) (hn : k ≤ n)
    (hz : ‖z‖ < ((m:ℝ)*n)/k) (j : ℕ) (hj : j ≤ k) : q m n k z j 0=1 := by
  simpa [q,Nat.choose_zero_right] using WastlundQueueDeathReference.base hk hm hn hz j hj

/-- The exact row, with no division by the preceding binomial coefficient.
In particular it includes the upper death level and all saturated short dimensions. -/
theorem row {m n k i d : ℕ} {z : ℂ} (hk : 0 < k) (hm : k < m) (hn : k ≤ n)
    (hj : i+1 ≤ k) (hd : d+1 ≤ i+1) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    ((i:ℂ)+1)*(((m-(d+1):ℕ):ℂ)-((i-d:ℕ):ℂ)*price n k (i+1) z)*q m n k z (i+1) (d+1) =
      ((m:ℂ)-((i:ℂ)+1)*price n k (i+1) z)*((i-d:ℕ):ℂ)*q m n k z i (d+1)+
      ((i:ℂ)+1)*((d:ℂ)+1)*q m n k z (i+1) d := by
  have hp : (((i+1).choose (d+1)):ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hd).ne'
  have ca : ((i:ℂ)+1)*(i.choose (d+1):ℂ) =
      (((i+1).choose (d+1)):ℂ)*((i-d:ℕ):ℂ) := by
    have h := congrArg (fun a : ℕ => (a:ℂ)) (Nat.choose_mul_succ_eq i (d+1))
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.add_sub_add_right,
      mul_comm (i.choose (d+1):ℂ)] using h
  have cb : (((i+1).choose d):ℂ)*(((i-d:ℕ):ℂ)+1) =
      (((i+1).choose (d+1)):ℂ)*((d:ℂ)+1) := by
    have eq : i+1-d=(i-d)+1 := by omega
    have h := congrArg (fun a : ℕ => (a:ℂ)) (Nat.choose_succ_right_eq (i+1) d).symm
    simpa only [eq,Nat.cast_mul,Nat.cast_add,Nat.cast_one] using h
  have hf := WastlundQueueDeathReference.flux hk hm hn hj hd hz
  rw [← expansion m n k z (i+1) (d+1),
    ← expansion m n k z i (d+1),← expansion m n k z (i+1) d] at hf
  apply mul_left_cancel₀ hp
  linear_combination ((i:ℂ)+1)*hf+
    (((m:ℂ)-((i:ℂ)+1)*price n k (i+1) z)*q m n k z i (d+1))*ca+
    (((i:ℂ)+1)*q m n k z (i+1) d)*cb

end WastlundQueueDeathBinomial
