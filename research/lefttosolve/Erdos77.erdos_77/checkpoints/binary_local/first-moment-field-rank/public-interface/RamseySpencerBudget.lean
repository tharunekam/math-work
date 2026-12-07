module
prelude
public import RamseySpencerScale
public import Init.Omega
public import Init.Data.AC

@[expose] public section

namespace Erdos77RamseyEntropy

/-- Pure integer budget for the symmetric Lovász local lemma, with 3
as a strict rational upper bound for exp(1). Here c is the number of
(k-2)-sets and E the number of edges of a k-clique. -/
theorem spencer_integer_budget (t E c : Nat) (large : 123≤t)
    (edges : 2*E=(2*t+2)*(2*t+1)) (pos : 0<c)
    (count : factorial (2*t)*c≤((2*t+2)*2^t)^(2*t)) :
    6*(E*c+1)≤2^E := by
  let r := 2*t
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
    have pair : k*k = k*(r+1)+k := by
      calc
        _ = k*((r+1)+1) := rfl
        _ = _ := by rw [Nat.mul_add,Nat.mul_one]
    change 2*E = k*(r+1) at edges
    rw [←edges] at pair
    rw [Nat.pow_two]
    have hk : 2≤k := by dsimp [k]; omega
    omega
  have exactE : E=(3*t+1)+t*r := by
    have eq : (2*t+2)*(2*t+1)=2*((3*t+1)+t*r) := by
      dsimp only [r]
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.mul_assoc]
      omega
    omega
  have upper := spencer_scale t large
  change 3*k^k≤2^(3*t+1)*f at upper
  have sum : f*(6*(E*c+1))≤f*2^E := calc
    _ = 6*(E*(f*c)+f) := by
      rw [←Nat.mul_assoc f 6,Nat.mul_add,Nat.mul_one,Nat.mul_add]; ac_rfl
    _ ≤ 6*(E*W+W) := Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ count) fc)
    _ = (6*(E+1))*W := by rw [Nat.mul_assoc 6 (E+1) W,Nat.add_mul,Nat.one_mul]
    _ ≤ (3*k^2)*W := Nat.mul_le_mul_right _ ek
    _ = (3*k^k)*(2^t)^r := by
      dsimp only [W]
      rw [Nat.mul_pow,show k^k=k^2*k^r by rw [←Nat.pow_add]; congr 1; dsimp [k]; omega]
      ac_rfl
    _ ≤ (2^(3*t+1)*f)*(2^t)^r := Nat.mul_le_mul_right _ upper
    _ = f*2^E := by rw [exactE,Nat.pow_add,Nat.pow_mul]; ac_rfl
  exact Nat.le_of_mul_le_mul_left sum fpos

end Erdos77RamseyEntropy

#print axioms Erdos77RamseyEntropy.spencer_integer_budget
