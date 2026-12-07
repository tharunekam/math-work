module
prelude
public import RamseySpencerScale
public import Init.Omega
public import Init.Data.AC

@[expose] public section

namespace Erdos77RamseyEntropy

/-- Upper bound on the entire integer local-lemma budget. The two powers
of 2 coincide at k=2t+2 and leave more room when k is larger. -/
theorem spencer_all_integer_budget (r t E c : Nat) (large : 248≤r+2) (scale : 2*t≤r)
    (edges : 2*E=(r+2)*(r+1)) (pos : 0<c)
    (count : factorial r*c≤((r+2)*2^t)^r) : 6*(E*c+1)≤2^E := by
  let k := r+2
  let f := factorial r
  let W := (k*2^t)^r
  change f*c≤W at count
  have fpos : 0<f := by
    have h (j : Nat) : 0<factorial j := by
      induction j with
      | zero => decide
      | succ j ih => exact Nat.mul_pos (Nat.succ_pos _) ih
    exact h r
  have fc : f≤W := by
    have h := Nat.mul_le_mul_left f (show 1≤c by omega)
    rw [Nat.mul_one] at h
    exact Nat.le_trans h count
  have ek : 6*(E+1)≤3*k^2 := by
    have pair : k*k=k*(r+1)+k := by
      calc
        _ = k*((r+1)+1) := rfl
        _ = _ := by rw [Nat.mul_add,Nat.mul_one]
    change 2*E = k*(r+1) at edges
    rw [←edges] at pair
    rw [Nat.pow_two]
    have hk : 2≤k := by dsimp [k]; omega
    omega
  have exponent : 3*k-4+(t*r)*2≤2*E := by
    have h := Nat.mul_le_mul_right r scale
    have ee := edges
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one] at ee
    rw [Nat.mul_assoc 2 t r] at h
    rw [Nat.mul_comm (t*r) 2]
    dsimp only [k]; omega
  have numerator : f*(6*(E*c+1))≤(3*k^k)*(2^t)^r := calc
    _ = 6*(E*(f*c)+f) := by
      rw [←Nat.mul_assoc f 6,Nat.mul_add,Nat.mul_one,Nat.mul_add]; ac_rfl
    _ ≤ 6*(E*W+W) := Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ count) fc)
    _ = (6*(E+1))*W := by rw [Nat.mul_assoc 6 (E+1) W,Nat.add_mul,Nat.one_mul]
    _ ≤ (3*k^2)*W := Nat.mul_le_mul_right _ ek
    _ = _ := by
      dsimp only [W]
      rw [Nat.mul_pow,show k^k=k^2*k^r by rw [←Nat.pow_add]; congr 1; dsimp [k]; omega]
      ac_rfl
  have sq : ((3*k^k)*(2^t)^r)^2 ≤ (f*2^E)^2 := calc
    _ = (9*(k^k)^2)*2^((t*r)*2) := by
      rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul 2 t r,←Nat.pow_mul 2 (t*r) 2]
    _ ≤ (2^(3*k-4)*f^2)*2^((t*r)*2) := Nat.mul_le_mul_right _ (spencer_reduced_square r large)
    _ = f^2 * 2^(3*k-4+(t*r)*2) := by rw [Nat.pow_add]; ac_rfl
    _ ≤ f^2*2^(2*E) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2) exponent)
    _ = _ := by rw [Nat.mul_pow,←Nat.pow_mul,Nat.mul_comm E 2]
  have linear : (3*k^k)*(2^t)^r ≤ f*2^E := by
    by_cases ok : (3*k^k)*(2^t)^r ≤ f*2^E
    · exact ok
    have bad := Nat.pow_lt_pow_left (show f*2^E<(3*k^k)*(2^t)^r by omega) (by decide : 2≠0)
    omega
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans numerator linear) fpos

end Erdos77RamseyEntropy

#print axioms Erdos77RamseyEntropy.spencer_all_integer_budget
