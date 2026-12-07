module
prelude
public import RamseyMinimumCost
public import Init.Omega
public import Init.Data.AC

public section

namespace Erdos77RankCost

private theorem quadratic_cover (q : Nat) (large : 6≤q) : (q+1)*(q+1)≤2^q := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le large
  clear large
  induction j with
  | zero => decide
  | succ j ih =>
    let x := 6+j+1
    have sq : 3*x≤x*x := Nat.mul_le_mul_right x (by dsimp only [x]; omega)
    have step : (x+1)*(x+1)≤(x*x)*2 := by
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
      dsimp only [x] at sq ⊢
      omega
    change (x+1)*(x+1)≤2^(6+j+1)
    rw [Nat.pow_succ]
    exact Nat.le_trans step (Nat.mul_le_mul_right 2 ih)

/-- An explicit eventual modulus for dyadic rounding: p·ceil(log₂ k)≤k
once k reaches (p+6)(p+1). -/
theorem eventually_small_height (p k : Nat) (large : (p+6)*(p+1)≤k) :
    p*height k≤k := by
  let d:=p+1
  let q:=k/d
  have dp : 0<d := Nat.succ_pos _
  have qlarge : p+6≤q := (Nat.le_div_iff_mul_le dp).mpr large
  have cover : k≤2^q := by
    have decomposition : d*q+k%d=k := Nat.div_add_mod k d
    have rem : k%d<d := Nat.mod_lt k dp
    have upper : k≤d*(q+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
    have dd : d≤q+1 := by dsimp only [d]; omega
    exact Nat.le_trans upper (Nat.le_trans (Nat.mul_le_mul_right (q+1) dd) (quadratic_cover q (by omega)))
  have hq := (height_le_iff k q).mpr cover
  calc
    p*height k ≤ p*q := Nat.mul_le_mul_left _ hq
    _ ≤ d*q := Nat.mul_le_mul_right _ (Nat.le_succ _)
    _ ≤ k := Nat.mul_div_le _ _

end Erdos77RankCost

#print axioms Erdos77RankCost.eventually_small_height
