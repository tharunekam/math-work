prelude
import Init.Omega
import Init.Data.Nat.Lemmas
import Init.Data.AC

namespace Erdos77Level

/-- The three-step entropy margin is exactly 128/125. -/
set_option exponentiation.threshold 1024 in
private theorem blocks (n : Nat) :
    2*(300+n+1)*125^(300+n) ≤ 128^(300+n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    let t := 300+n
    have step : 2*(t+2)*125 ≤ 128*(2*(t+1)) := by dsimp [t]; omega
    change 2*(t+1+1)*125^(t+1) ≤ 128^(t+1)
    rw [Nat.pow_succ 125, Nat.pow_succ 128]
    calc
      _ = (2*(t+2)*125)*125^t := by ac_rfl
      _ ≤ (128*(2*(t+1)))*125^t := Nat.mul_le_mul_right _ step
      _ = (2*(t+1)*125^t)*128 := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ ih

theorem high_weight (k : Nat) (big : 900≤k) :
    2*(k/3+1)*5^k ≤ 2^(k+2*(k-k/3)) := by
  let t := k/3
  let r := k%3
  have between : 300≤t := by dsimp [t]; omega
  have h := blocks (t-300)
  rw [show 300+(t-300)=t by omega] at h
  have split : 3*t+r=k := by dsimp [t,r]; omega
  have exp : 7*t+3*r=k+2*(k-k/3) := by dsimp [t,r]; omega
  have five : 5^k=125^t*5^r := by
    calc
      _ = 5^(3*t+r) := by rw [split]
      _ = _ := by rw [Nat.pow_add,Nat.pow_mul]
  calc
    _ = (2*(t+1)*125^t)*5^r := by change 2*(t+1)*5^k=_; rw [five]; ac_rfl
    _ ≤ 128^t*8^r := Nat.mul_le_mul h (Nat.pow_le_pow_left (by decide : 5≤8) r)
    _ = 2^(7*t+3*r) := by rw [Nat.pow_add,Nat.pow_mul,Nat.pow_mul]
    _ = _ := by rw [exp]

private theorem quadratic (n : Nat) : 2*(8+n+1)*(8+n)≤2^(8+n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    let t := 8+n
    have step : t+2≤2*t := by dsimp [t]; omega
    change 2*(t+1+1)*(t+1)≤2^(t+1)
    rw [Nat.pow_succ]
    calc
      _ = (t+2)*(2*(t+1)) := by ac_rfl
      _ ≤ (2*t)*(2*(t+1)) := Nat.mul_le_mul_right _ step
      _ = (2*(t+1)*t)*2 := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ ih

/-- When the actual Ramsey threshold exceeds (18/5)^k, width floor(k/3)
absorbs the small traces and the maximum clique within one degree budget. -/
theorem high_level_charge (k L D : Nat) (big : 900≤k)
    (level : 18^k≤5^k*D)
    (width : L*2^(2*(k-k/3))≤3^(2*k)) :
    (k/3+1)*(L+k)≤D := by
  let t := k/3
  let e := 2*(k-t)
  have scale := high_weight k big
  change 2*(t+1)*5^k≤2^(k+e) at scale
  have first : 2*((t+1)*L)≤D := by
    have both : (2*((t+1)*L))*(5^k*2^e)≤D*(5^k*2^e) := by
      calc
        _ = (2*(t+1)*5^k)*(L*2^e) := by ac_rfl
        _ ≤ (2*(t+1)*5^k)*3^(2*k) := Nat.mul_le_mul_left _ width
        _ ≤ 2^(k+e)*3^(2*k) := Nat.mul_le_mul_right _ scale
        _ = 18^k*2^e := by
          rw [Nat.pow_add 2 k e,Nat.pow_mul 3 2 k,show 18^k=2^k*9^k by rw [←Nat.mul_pow]]
          ac_rfl
        _ ≤ (5^k*D)*2^e := Nat.mul_le_mul_right _ level
        _ = _ := by ac_rfl
    exact Nat.le_of_mul_le_mul_right both (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
  have base : 2^k≤D := by
    have ten : 2^k*5^k≤5^k*D := by
      rw [←Nat.mul_pow]
      exact Nat.le_trans (Nat.pow_le_pow_left (by decide : 2*5≤18) k) level
    rw [Nat.mul_comm (5^k) D] at ten
    exact Nat.le_of_mul_le_mul_right ten (Nat.pow_pos (by decide))
  have polys := quadratic (k-8)
  rw [show 8+(k-8)=k by omega] at polys
  have smaller : t+1≤k+1 := by dsimp [t]; omega
  have poly := Nat.le_trans (Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 smaller)) (Nat.le_trans polys base)
  rw [Nat.mul_assoc] at poly
  change (t+1)*(L+k)≤D
  rw [Nat.mul_add]
  omega

end Erdos77Level

#print axioms Erdos77Level.high_weight
#print axioms Erdos77Level.high_level_charge
