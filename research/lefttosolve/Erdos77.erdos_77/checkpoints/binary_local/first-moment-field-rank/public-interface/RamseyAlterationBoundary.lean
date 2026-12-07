module
public import RamseyPascalEight
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

namespace Erdos77RamseyEntropy

private def pascal : Erdos77Pascal.Triangle where
  c := Nat.choose
  bottom := Nat.choose_zero_right
  empty := Nat.choose_zero_succ
  step := Nat.choose_succ_succ'

private theorem eight_seed (r : ℕ) : 16^r ≤ 2*((8*(r+1)).choose r) := by
  apply Erdos77Pascal.eightfold pascal
  · change 16^8 ≤ Nat.choose 64 8
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · intro s hs
    change 16^s ≤ 2*((8*(s+1)).choose s)
    have ht : ∀ x : Fin 8, 16^x.val ≤ 2*((8*(x.val+1)).descFactorial x.val / x.val.factorial) := by
      decide +kernel
    rw [Nat.choose_eq_descFactorial_div_factorial]
    exact ht ⟨s,hs⟩

/-- A dyadic binomial lower bound valid at every sample size r. -/
theorem eightfold_binomial_lower (r t : ℕ) (ht : 3≤t) :
    (2*2^t)^r≤2*(((r+1)*2^t).choose r) := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le ht
  have powt : 2^t=2^j*8 := by rw [hj,Nat.pow_add]; exact Nat.mul_comm _ _
  have number : 2*2^t=2^j*16 := by rw [powt,show 16=2*8 from rfl]; ac_rfl
  have ground : 2^j*(8*(r+1))=(r+1)*2^t := by rw [powt]; ac_rfl
  have h := Erdos77Pascal.dyadic_lift pascal (8*(r+1)) 16 r (eight_seed r) j
  change (2^j*16)^r≤2*((2^j*(8*(r+1))).choose r) at h
  simpa only [number,ground] using h

/-- Throughout k≤2t+2, the marginal forbidden-clique count at the desired
surviving order pays the full one-vertex alteration budget. -/
theorem alteration_boundary_slope (t k : ℕ) (hk : 0<k) (short : k≤2*t+2) :
    2^(k.choose 2) ≤ 2*((k*2^t).choose (k-1)) := by
  by_cases small : t<3
  · have ht : ∀ x : Fin 3, ∀ y : Fin 7, 0<y.val → y.val≤2*x.val+2 →
        2^(y.val.choose 2) ≤ 2*((y.val*2^x.val).choose (y.val-1)) := by
      simp only [Nat.choose_eq_descFactorial_div_factorial]
      decide +kernel
    exact ht ⟨t,small⟩ ⟨k,by omega⟩ hk short
  let r := k-1
  have pairs : k.choose 2 ≤ (t+1)*r := by
    rw [Nat.choose_two_right]
    have h := Nat.mul_le_mul_right (k-1) short
    have eq : (2*t+2)*(k-1)=2*((t+1)*r) := by
      dsimp [r]
      rw [show 2*t+2=2*(t+1) by omega]
      ac_rfl
    rw [eq] at h
    omega
  have h := eightfold_binomial_lower r t (by omega)
  have e : r+1=k := by dsimp [r]; omega
  calc
    _ ≤ 2^((t+1)*r) := Nat.pow_le_pow_right (by decide : 0<2) pairs
    _ = (2*2^t)^r := by rw [Nat.pow_mul,Nat.pow_succ,Nat.mul_comm (2^t) 2]
    _ ≤ _ := by simpa only [e] using h

/-- Failure holds for every original graph size when k≤2t+2. -/
theorem alteration_boundary_failure (t k n : ℕ) (hk : 0<k) (short : k≤2*t+2)
    (hn : k*2^t≤n) : (n-k*2^t)*2^(k.choose 2) < 2*(n.choose k) := by
  have hsize : k≤k*2^t := by
    have h : 1≤2^t := Nat.pow_pos (by decide : 0<2)
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left k h
  have pos : 0<(k*2^t).choose ((k-1)+1) := Nat.choose_pos (by omega)
  have h := Erdos77Pascal.strict_alteration_failure pascal (k*2^t) (k-1)
    (2^(k.choose 2)) pos (alteration_boundary_slope t k hk short) n hn
  change (n-k*2^t)*2^(k.choose 2) < 2*(n.choose ((k-1)+1)) at h
  simpa only [show (k-1)+1=k by omega] using h

end Erdos77RamseyEntropy

#print axioms Erdos77RamseyEntropy.eightfold_binomial_lower
#print axioms Erdos77RamseyEntropy.alteration_boundary_slope
#print axioms Erdos77RamseyEntropy.alteration_boundary_failure
