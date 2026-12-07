prelude
import RamseyPaleyHashFour

namespace Erdos77PaleyMaskArithmetic

open Erdos77PaleyPerfectHash

/-- A word with r pentagon positions contributes one payload per pair and one
independent family index. The optional unpaired position carries a fixed letter. -/
def pay (r : Nat) := hashRows (r/2)*5^(r/2)

theorem floor_all (t : Nat) : 1005^t ≤ 2*(hashRows t*5^t)*200^t := by
  have hq : 1 ≤ hashRows t := (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0<200))).mpr
    (by simpa only [Nat.one_mul] using Nat.pow_le_pow_left (by decide : 200≤201) t)
  have hr := Nat.mod_lt (201^t) (Nat.pow_pos (by decide : 0<200) : 0<200^t)
  have he := Nat.div_add_mod (201^t) (200^t)
  change 200^t*hashRows t + 201^t%200^t = 201^t at he
  have hd : 200^t ≤ 200^t*hashRows t := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (200^t) hq
  have h : 201^t ≤ 2*(hashRows t*200^t) := by rw [Nat.mul_comm (hashRows t)]; omega
  calc
    _ = 201^t*5^t := by rw [←Nat.mul_pow]
    _ ≤ (2*(hashRows t*200^t))*5^t := Nat.mul_le_mul_right _ h
    _ = _ := by ac_rfl

private theorem paired (t : Nat) : 2241^(2*t) ≤ 2*(hashRows t*5^t)*1000^(2*t) := by
  apply Nat.le_of_mul_le_mul_right (c:=200^t) _ (Nat.pow_pos (by decide))
  calc
    _ = (2241^2*200)^t := by rw [Nat.mul_pow,Nat.pow_mul]
    _ ≤ (1005*1000^2)^t := Nat.pow_le_pow_left (by decide) _
    _ = 1005^t*1000^(2*t) := by rw [Nat.mul_pow,Nat.pow_mul]
    _ ≤ (2*(hashRows t*5^t)*200^t)*1000^(2*t) := Nat.mul_le_mul_right _ (floor_all t)
    _ = _ := by ac_rfl

theorem one_mask (r : Nat) : 2241^r ≤ 5*pay r*1000^r := by
  let t := r/2
  have cases : r=2*t ∨ r=2*t+1 := by dsimp [t]; omega
  change 2241^r ≤ 5*(hashRows t*5^t)*1000^r
  rcases cases with h|h
  · rw [h]
    exact Nat.le_trans (paired t) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 2≤5)))
  · rw [h,Nat.pow_succ,Nat.pow_succ]
    calc
      _ ≤ (2*(hashRows t*5^t)*1000^(2*t))*2241 := Nat.mul_le_mul_right _ (paired t)
      _ = (2*2241)*((hashRows t*5^t)*1000^(2*t)) := by ac_rfl
      _ ≤ (5*1000)*((hashRows t*5^t)*1000^(2*t)) := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ac_rfl

/-- Exact ternary-mask recursion, where either isolate keeps r unchanged and
the pentagon tag increments the number of available rim positions. -/
def mass (f : Nat → Nat) : Nat → Nat → Nat
  | 0,r => f r
  | s+1,r => 2*mass f s r+mass f s (r+1)

private theorem shifted (s r : Nat) : 2241^r*4241^s ≤ 5*(mass pay s r)*1000^(r+s) := by
  induction s generalizing r with
  | zero => simpa [mass] using one_mask r
  | succ s ih =>
    calc
      _ = (2241^r*4241^s)*(2000+2241) := by rw [Nat.pow_succ,Nat.mul_assoc]
      _ = 2000*(2241^r*4241^s)+2241^(r+1)*4241^s := by rw [Nat.mul_add,Nat.pow_succ]; ac_rfl
      _ ≤ 2000*(5*mass pay s r*1000^(r+s))+
           5*mass pay s (r+1)*1000^(r+1+s) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (ih r)) (ih (r+1))
      _ = _ := by
        rw [show r+1+s=r+s+1 by omega,show r+(s+1)=r+s+1 by omega,Nat.pow_succ]
        simp only [mass,Nat.mul_add,Nat.add_mul]
        rw [show (2000:Nat)=2*1000 by decide]
        ac_rfl

/-- The total number of messages across all isolate patterns at least
(4241/1000)^s / 5, uniformly in the full word length s. -/
theorem rate (s : Nat) : 4241^s ≤ 5*(mass pay s 0)*1000^s := by
  simpa using shifted s 0

end Erdos77PaleyMaskArithmetic

#print axioms Erdos77PaleyMaskArithmetic.floor_all
#print axioms Erdos77PaleyMaskArithmetic.one_mask
#print axioms Erdos77PaleyMaskArithmetic.rate
