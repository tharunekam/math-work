prelude
import Init.Omega
import Init.Data.Nat.Lemmas
import Init.Data.AC

namespace Erdos77TraceReserve

private theorem polynomial_step (a b t : Nat) (index : 3≤t) (ratio : 25*a≤16*b) :
    (t+2)*(t+2)*a≤(t+1)*(t+1)*b := by
  have linear : 4*(t+2)≤5*(t+1) := by omega
  have quad : 16*((t+2)*(t+2))≤25*((t+1)*(t+1)) := by
    calc
      _ = (4*(t+2))*(4*(t+2)) := by change (4*4)*_= _; ac_rfl
      _ ≤ (5*(t+1))*(5*(t+1)) := Nat.mul_le_mul linear linear
      _ = _ := by change _ = (5*5)*_; ac_rfl
  have full : 16*((t+2)*(t+2)*a)≤16*((t+1)*(t+1)*b) := by
    calc
      _ = (16*((t+2)*(t+2)))*a := by ac_rfl
      _ ≤ (25*((t+1)*(t+1)))*a := Nat.mul_le_mul_right _ quad
      _ = ((t+1)*(t+1))*(25*a) := by ac_rfl
      _ ≤ ((t+1)*(t+1))*(16*b) := Nat.mul_le_mul_left _ ratio
      _ = _ := by ac_rfl
  exact Nat.le_of_mul_le_mul_left full (by decide)

set_option exponentiation.threshold 5000 in
set_option maxRecDepth 10000 in
private theorem weighted_block (t : Nat) (large : 18≤t) :
    8*((t+1)*(t+1))*(26^52)^t≤(2^25*24^48)^t := by
  let a := 26^52
  let b := 2^25*24^48
  have ratio : 25*a≤16*b := by decide
  have all (j : Nat) : 8*((18+j+1)*(18+j+1))*a^(18+j)≤b^(18+j) := by
    induction j with
    | zero => decide
    | succ j ih =>
      let u := 18+j
      have improve := polynomial_step a b u (by dsimp [u]; omega) ratio
      change 8*((u+2)*(u+2))*a^(u+1)≤b^(u+1)
      rw [Nat.pow_succ,Nat.pow_succ]
      calc
        _ = (8*a^u)*((u+2)*(u+2)*a) := by ac_rfl
        _ ≤ (8*a^u)*((u+1)*(u+1)*b) := Nat.mul_le_mul_left _ improve
        _ = (8*((u+1)*(u+1))*a^u)*b := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_right b ih
  have h := all (t-18)
  rw [show 18+(t-18)=t by omega] at h
  exact h

theorem weighted_blocks (t s : Nat) (large : 18≤t) :
    8*((t+1)*(t+1))*26^(52*t+2*s)≤2^(25*t+s)*24^(48*t+2*s) := by
  have blocks := weighted_block t large
  have tail := Nat.pow_le_pow_left (show 26^2≤2*24^2 by decide) s
  calc
    _ = (8*((t+1)*(t+1))*(26^52)^t)*(26^2)^s := by rw [Nat.pow_add,←Nat.pow_mul,←Nat.pow_mul]; ac_rfl
    _ ≤ (2^25*24^48)^t*(2*24^2)^s := Nat.mul_le_mul blocks tail
    _ = _ := by
      rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,Nat.pow_add 2,Nat.pow_add 24]
      ac_rfl

theorem tilted_reserve (k A B : Nat) (large : 450≤k)
    (first : A*24^(k-k/25)≤25^k) (second : B*25^k≤26^(k+k/25)) :
    (k/25+1)*(A*B)≤2^((k-2)/2) := by
  let t := k/25
  let s := k%25
  have ksplit : k=25*t+s := by dsimp [t,s]; omega
  have enough : 18≤t := by dsimp [t]; omega
  have both : (A*B)*24^(k-t)≤26^(k+t) := by
    calc
      _ = B*(A*24^(k-t)) := by ac_rfl
      _ ≤ B*25^k := Nat.mul_le_mul_left B first
      _ ≤ _ := second
  have squared := Nat.pow_le_pow_left both 2
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul] at squared
  have scale := weighted_blocks t s enough
  rw [←show (k+t)*2=52*t+2*s by omega,←show (k-t)*2=48*t+2*s by omega,
    ←ksplit] at scale
  have scaled : (8*((t+1)*(A*B))^2)*24^((k-t)*2)≤2^k*24^((k-t)*2) := by
    calc
      _ = (8*((t+1)*(t+1)))*((A*B)^2*24^((k-t)*2)) := by simp only [Nat.pow_two]; ac_rfl
      _ ≤ _ := Nat.le_trans (Nat.mul_le_mul_left (8*((t+1)*(t+1))) squared) scale
  have stripped := Nat.le_of_mul_le_mul_right scaled (Nat.pow_pos (by decide : 0<24))
  let h := (k-2)/2
  have relaxed := Nat.le_trans stripped (Nat.pow_le_pow_right (by decide : 0<2)
    (show k≤h*2+3 by dsimp [h]; omega))
  rw [Nat.pow_add,Nat.mul_comm (2^(h*2)) (2^3),Nat.pow_mul] at relaxed
  have last : ((t+1)*(A*B))^2≤(2^h)^2 := Nat.le_of_mul_le_mul_left relaxed (by decide)
  apply Nat.le_of_not_gt
  intro contrary
  have strict := Nat.mul_self_lt_mul_self contrary
  exact (Nat.not_le_of_gt strict) (by simpa only [Nat.pow_two] using last)

theorem square_under_first_moment (k : Nat) (large : 20≤k) : k*k≤2^((k-2)/2) := by
  have step (j : Nat) (big : 20≤j) (prev : j*j≤2^((j-2)/2)) :
      (j+2)*(j+2)≤2^(((j+2)-2)/2) := by
    have compare := Nat.mul_le_mul_right j (show 5≤j by omega)
    have grow : (j+2)*(j+2)≤2*(j*j) := by
      simp only [Nat.add_mul,Nat.mul_add]
      rw [Nat.mul_comm j 2]
      omega
    rw [show ((j+2)-2)/2=(j-2)/2+1 by omega,Nat.pow_succ,Nat.mul_comm _ 2]
    exact Nat.le_trans grow (Nat.mul_le_mul_left 2 prev)
  have all (j : Nat) : (20+j)*(20+j)≤2^(((20+j)-2)/2) ∧
      (21+j)*(21+j)≤2^(((21+j)-2)/2) := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [show 20+(j+1)=21+j by omega,show 21+(j+1)=(20+j)+2 by omega]
      exact ⟨ih.2,step (20+j) (by omega) ih.1⟩
  have h := (all (k-20)).1
  rwa [show 20+(k-20)=k by omega] at h

end Erdos77TraceReserve

#print axioms Erdos77TraceReserve.weighted_blocks
#print axioms Erdos77TraceReserve.tilted_reserve
#print axioms Erdos77TraceReserve.square_under_first_moment
