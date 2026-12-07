prelude
import Init.Data.Nat.Lemmas
import Init.Omega

namespace OeisA67599Research

private theorem exp_compare {q e s j k : Nat}
    (hb : q^(e-2) < 10^(2*s+j+7)) (hq : 10^k ≤ q) :
    k*(e-2)<2*s+j+7 := by
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp
  rw [Nat.pow_mul]
  exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_left hq _) hb

private theorem ten_ge_succ (j : Nat) : j+1 ≤ 10^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Nat.pow_succ]
    omega

/-- If q is the largest prime and s primes occur to exponent one, the decimal
width bound for j trailing zeroes forces the stated integer lower bound for s. -/
theorem singleton_count_of_trailing_width {q s j : Nat} (hj : 4 ≤ j)
    (hq : 5 ≤ q) (hs : s+1 ≤ q)
    (hb : q^(10^j-2) < 10^(2*s+j+7)) :
    j*10^j < 2*s+3*j+7 := by
  let b : Nat := 10^(j-1)
  let e : Nat := 10^j
  have hj' : j=(j-1)+1 := by omega
  have he : e=10*b := by
    dsimp only [e,b]
    conv => lhs; rw [hj', Nat.pow_succ]
    exact Nat.mul_comm _ _
  have hjb : j ≤ b := by
    have h := ten_ge_succ (j-1)
    dsimp only [b]
    omega
  have hq2 : 10 ≤ q^2 := Nat.le_trans (by decide : 10≤5^2) (Nat.pow_le_pow_left hq _)
  have hc : 10^(e-2) < 10^((2*s+j+7)*2) := by
    calc
      10^(e-2) ≤ (q^2)^(e-2) := Nat.pow_le_pow_left hq2 _
      _ = (q^(e-2))^2 := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm 2]
      _ < (10^(2*s+j+7))^2 := Nat.pow_lt_pow_left hb (by decide)
      _ = _ := (Nat.pow_mul _ _ _).symm
  have hc' := (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp hc
  have hbs : b ≤ s := by omega
  have h1 : (j-1)*(e-2)<2*s+j+7 := exp_compare hb (Nat.le_trans hbs (by omega : s≤q))
  have hk : 3*(e-2) ≤ (j-1)*(e-2) := Nat.mul_le_mul_right (e-2) (by omega)
  have hqe : e ≤ q := by omega
  have h2 : j*(e-2)<2*s+j+7 := exp_compare hb hqe
  have hx : j*e = j*(e-2)+2*j := by
    calc
      j*e = j*((e-2)+2) := congrArg (fun n => j*n) (by omega)
      _ = _ := by rw [Nat.mul_add, Nat.mul_comm j 2]
  change j*e < 2*s+3*j+7
  omega

end OeisA67599Research
