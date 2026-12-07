module
prelude
public import Init.ByCases
public import Init.Omega
public import Init.Data.Nat.Lemmas
public import Init.Data.Nat.Div.Lemmas
public import Init.Data.AC

@[expose] public section

namespace Erdos77PivotReserve

def pivot (k t : Nat) := t+(k-1)*2^t

def reserve (k t : Nat) := (k-1)*2^t+2^t/2

private theorem twice_le_pow (r : Nat) : 2*r≤2^r := by
  cases r with
  | zero => decide
  | succ r =>
    have h : r+1≤2^r := Nat.lt_two_pow_self
    rw [Nat.pow_succ, Nat.mul_comm (2^r) 2]
    exact Nat.mul_le_mul_left 2 h

/-- The worst pivot term across all splits of t into rank and error
budget is exactly floor(2^t/2). -/
theorem split_upper (k t r s : Nat) (split : r+s≤t) : pivot k r*2^s≤reserve k t := by
  have mono := Nat.pow_le_pow_right (by decide : 0<2) split
  have dy : (2*r)*2^s≤2^t :=
    Nat.le_trans (Nat.mul_le_mul_right _ (twice_le_pow r)) (by simpa only [Nat.pow_add] using mono)
  have term : r*2^s≤2^t/2 := (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr (by
    calc
      _ = (2*r)*2^s := by ac_rfl
      _ ≤ _ := dy)
  have edges := Nat.mul_le_mul_left (k-1) mono
  unfold pivot reserve
  rw [Nat.add_mul,Nat.mul_assoc,←Nat.pow_add]
  omega

theorem split_attained (k t : Nat) :
    ∃ r s, r+s=t ∧ pivot k r*2^s=reserve k t := by
  cases t with
  | zero =>
    refine ⟨0,0,rfl,?_⟩
    simp only [pivot,reserve,Nat.pow_zero,Nat.zero_add,Nat.mul_one,show 1/2=0 from rfl,Nat.add_zero]
  | succ t =>
    refine ⟨1,t,by omega,?_⟩
    have div : 2^(t+1)/2=2^t := by rw [Nat.pow_succ,Nat.mul_div_cancel _ (by decide : 0<2)]
    unfold pivot reserve
    rw [div,Nat.pow_one,Nat.pow_succ,Nat.add_mul,Nat.one_mul]
    ac_rfl

theorem rank_forced (k N t r : Nat) (more : pivot k t<N) (cap : N≤pivot k r) : t<r := by
  by_cases good : t<r
  · exact good
  have le : r≤t := by omega
  have mono := Nat.mul_le_mul_left (k-1) (Nat.pow_le_pow_right (by decide : 0<2) le)
  unfold pivot at more cap
  omega

theorem edit_forced (k N t r s e : Nat) (more : reserve k t<N) (split : r+s≤t)
    (density : N^2≤pivot k r*(2*e+N)) : N*2^s < 2*e+N := by
  have cap := Nat.lt_of_le_of_lt (split_upper k t r s split) more
  have pos : 0<2*e+N := by omega
  have h : N*(N*2^s)<N*(2*e+N) := calc
    _ = N^2*2^s := by rw [Nat.pow_two,Nat.mul_assoc]
    _ ≤ (pivot k r*(2*e+N))*2^s := Nat.mul_le_mul_right _ density
    _ = (pivot k r*2^s)*(2*e+N) := by ac_rfl
    _ < _ := Nat.mul_lt_mul_of_pos_right cap pos
  by_cases good : N*2^s < 2*e+N
  · exact good
  have opposite := Nat.mul_le_mul_left N (show 2*e+N ≤ N*2^s by omega)
  omega

end Erdos77PivotReserve

#print axioms Erdos77PivotReserve.split_upper
#print axioms Erdos77PivotReserve.split_attained
#print axioms Erdos77PivotReserve.rank_forced
#print axioms Erdos77PivotReserve.edit_forced
