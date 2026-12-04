import QueueOccupationMoments
import QueueOccupationRow

noncomputable section
open scoped BigOperators
namespace WastlundQueueOccupationNormalization
open WastlundQueueOccupationMoments WastlundQueueOccupationRow

/-- Positive normalization (nu+1)...(nu+d). It never divides by the horizon rate. -/
def rising (nu : ℕ) : ℕ → ℂ
  | 0 => 1
  | d+1 => ((nu:ℂ)+(d:ℂ)+1)*rising nu d

theorem rising_ne (nu d : ℕ) : rising nu d ≠ 0 := by
  induction d with
  | zero => simp [rising]
  | succ d ih =>
    rw [rising]
    apply mul_ne_zero _ ih
    exact_mod_cast (show nu+d+1 ≠ 0 by omega)

theorem rising_shift (nu d : ℕ) : ((nu:ℂ)+1)*rising (nu+1) d = rising nu (d+1) := by
  induction d with
  | zero => simp [rising]
  | succ d ih =>
    change ((nu:ℂ)+1)*((((nu+1:ℕ):ℂ)+(d:ℂ)+1)*rising (nu+1) d) =
      ((nu:ℂ)+((d+1:ℕ):ℂ)+1)*rising nu (d+1)
    push_cast
    linear_combination ((nu:ℂ)+(d:ℂ)+2)*ih

private theorem shiftSum (n : ℕ) (f : ℕ → ℂ) :
    (∑ r ∈ Finset.range (n+1), f r) = (∑ r ∈ Finset.range n, f (r+1)) + f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ _ (n+1), ih, Finset.sum_range_succ _ n]
    ring

theorem endpointMoment (n nu l : ℕ) (u : ℕ → ℂ) :
    incoming (n+1) l (endpoint nu u) = c 0 l*u 0 + (nu:ℂ)*occupation n l u := by
  unfold incoming occupation
  rw [shiftSum, Finset.mul_sum, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  simp only [endpoint]
  ring

/-- Zero ghosts is the total endpoint transform; positive indices are the
normalized occupations. These formulas include zero horizon rate. -/
def F (m n k : ℕ) (z : ℂ) (i : ℕ) : ℕ → ℂ
  | 0 => incoming (i+1) 0 (stages m n k z i)
  | d+1 => occupation i (d+1) (unscaled m n k z i) / rising (m-i) d

theorem occ_F (m n k : ℕ) (z : ℂ) (i d : ℕ) :
    occupation i (d+1) (unscaled m n k z i) =
      rising (m-i) d * F m n k z i (d+1) := by
  simp only [F]
  field_simp [rising_ne]

theorem previous (m n k : ℕ) (z : ℂ) (i d : ℕ) (hi : i+1 ≤ m) :
    incoming (i+1) d (stages m n k z i) = rising (m-(i+1)) d * F m n k z i d := by
  cases d with
  | zero => simp [rising,F]
  | succ d =>
    cases i with
    | zero => simp [stages, incoming, c, F, occupation]
    | succ i =>
      change incoming (i+1+1) (d+1) (endpoint (m-(i+1)) (unscaled m n k z (i+1))) = _
      rw [endpointMoment]
      have hc : c 0 (d+1) = 0 := by simp [c]
      rw [hc, zero_mul, zero_add, occ_F, ← mul_assoc]
      have hnu : m-(i+1) = (m-(i+1+1))+1 := by omega
      rw [hnu, Nat.cast_add, Nat.cast_one, rising_shift]

theorem positive (m n k : ℕ) (z : ℂ) (i d : ℕ)
    (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n) (hi : i+1 ≤ k)
    (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    let nu := ((m-(i+1):ℕ):ℂ)
    let t := price n k (i+1) z
    (nu+(d:ℂ)+1-((d:ℂ)+1)*t)*F m n k z (i+1) (d+1) =
      F m n k z i d + (nu+(d:ℂ)+1)*F m n k z i (d+1) +
      ((d:ℂ)+1+1)*t*(nu+(d:ℂ)+1)*F m n k z (i+1) (d+1+1) := by
  dsimp only
  let nu := m-(i+1)
  let t := price n k (i+1) z
  let u := unscaled m n k z (i+1)
  let e := stages m n k z i
  have hf (r : ℕ) (hr : r < i+1) :
      ((nu:ℂ)+((r:ℂ)+1)-((r:ℂ)+1)*t)*u r = e r+((r:ℂ)+1+1)*u (r+1) :=
    stageFlow hk hm hn hi hr hz
  have ht : u (i+1)=0 := outside le_rfl _ _ _
  have h := positiveBalance (i+1) d (nu:ℂ) t e u hf ht
  change (_:ℂ)*occupation (i+1) (d+1) (unscaled m n k z (i+1)) =
      incoming (i+1) d (stages m n k z i)+incoming (i+1) (d+1) (stages m n k z i)+
        _*occupation (i+1) (d+1+1) (unscaled m n k z (i+1)) at h
  rw [occ_F,occ_F,previous _ _ _ _ i d (hi.trans hm),previous _ _ _ _ i (d+1) (hi.trans hm)] at h
  simp only [rising] at h
  apply mul_left_cancel₀ (rising_ne (m-(i+1)) d)
  dsimp [nu,t] at h
  linear_combination h

end WastlundQueueOccupationNormalization
