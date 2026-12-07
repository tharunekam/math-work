prelude
import Init.Data.Nat.Lemmas
import Init.Data.List.Basic
import Init.Omega

namespace OeisA67599Research

/-- Generic numeric concatenation of valid blocks is strictly smaller than
the product of their place values, with a possible starting prefix. -/
theorem fold_code_lt_width_product (xs : List (Nat × Nat))
    (h : ∀ v, List.Mem v xs → v.1 < v.2) (c : Nat) :
    xs.foldl (fun a v => a*v.2+v.1) c <
      (c+1) * (xs.foldr (fun v a => v.2*a) 1) := by
  induction xs generalizing c with
  | nil => simp
  | cons v xs ih =>
    have head : v.1 < v.2 := h v (.head xs)
    have tail : ∀ u, List.Mem u xs → u.1 < u.2 := by
      intro u hu
      exact h u (.tail v hu)
    change xs.foldl (fun a v => a*v.2+v.1) (c*v.2+v.1) <
      (c+1)*(v.2*(xs.foldr (fun v a => v.2*a) 1))
    have hh := ih tail (c*v.2+v.1)
    have ht : c*v.2+v.1+1 ≤ (c+1)*v.2 := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    exact Nat.lt_of_lt_of_le hh (by
      simpa only [Nat.mul_assoc] using
        Nat.mul_le_mul_right (xs.foldr (fun v a => v.2*a) 1) ht)

/-- Width of a concatenated prime and exponent block. -/
theorem factor_block_lt_width {p e P E : Nat} (hp : p < P) (he : e < E) :
    p*E+e < P*E := by
  have hn : p*E+e < (p+1)*E := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  exact Nat.lt_of_lt_of_le hn (Nat.mul_le_mul_right E (by omega))

private theorem linear_le_binary (a : Nat) : a+4 ≤ 2^(a+2) := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [show a+1+2=(a+2)+1 by omega, Nat.pow_succ]
    omega

/-- Every repeated factor loses at least the square-power ratio once its
one-digit exponent case and coarse decimal place bound are known. -/
theorem repeated_exponent_width {p a E : Nat} (hp : 2 ≤ p)
    (hsmall : a < 10 → E ≤ 10) (hwidth : E ≤ 10*a) :
    E ≤ 10*p^(a-2) := by
  by_cases h : a < 10
  · have hpow : 1 ≤ p^(a-2) := Nat.one_le_pow _ _ (by omega)
    exact Nat.le_trans (hsmall h) (by omega)
  · have hn : a ≤ 2^(a-2) := by
      have hh := linear_le_binary (a-4)
      simpa only [show a-4+4=a by omega, show a-4+2=a-2 by omega] using hh
    have hx := Nat.pow_le_pow_left hp (a-2)
    have ht : a ≤ p^(a-2) := Nat.le_trans hn hx
    omega

private theorem linear_le_twice_binary (n : Nat) : n+2 ≤ 2*2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

/-- The numerical exponent also satisfies the replacement bound. -/
theorem exponent_le_twice_power {p a : Nat} (hp : 2 ≤ p) (ha : 2 ≤ a) :
    a ≤ 2*p^(a-2) := by
  have hn := linear_le_twice_binary (a-2)
  have hpw := Nat.pow_le_pow_left hp (a-2)
  have he : a-2+2=a := by omega
  rw [he] at hn
  exact Nat.le_trans hn (Nat.mul_le_mul_left 2 hpw)

/-- Replacing a repeated prime exponent by two increases the ratio of
the concatenated value to that prime power, even with both surrounding blocks. -/
theorem factor_exponent_replacement {p a E A S B : Nat}
    (hp : 2 ≤ p) (ha : 2 ≤ a)
    (hsmall : a < 10 → E ≤ 10) (hwidth : E ≤ 10*a) :
    (A*E*S+a*S+B)*p^2 ≤ (A*10*S+2*S+B)*p^a := by
  let t := p^(a-2)
  have he : E ≤ 10*t := repeated_exponent_width hp hsmall hwidth
  have ha' : a ≤ 2*t := exponent_le_twice_power hp ha
  have ht : 1 ≤ t := Nat.one_le_pow _ _ (by omega)
  have hfirst : A*E*S ≤ t*(A*10*S) := by
    have h := Nat.mul_le_mul_right S (Nat.mul_le_mul_left A he)
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
  have hsecond : a*S ≤ t*(2*S) := by
    have h := Nat.mul_le_mul_right S ha'
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
  have hlast : B ≤ t*B := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right B ht
  have hcode : A*E*S+a*S+B ≤ t*(A*10*S+2*S+B) := by
    simpa only [Nat.mul_add] using Nat.add_le_add (Nat.add_le_add hfirst hsecond) hlast
  have result := Nat.mul_le_mul_right (p^2) hcode
  have htq : t*p^2=p^a := by
    dsimp [t]
    rw [← Nat.pow_add, show a-2+2=a by omega]
  calc
    (A*E*S+a*S+B)*p^2 ≤ (t*(A*10*S+2*S+B))*p^2 := result
    _ = (A*10*S+2*S+B)*(t*p^2) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ = (A*10*S+2*S+B)*p^a := by rw [htq]

end OeisA67599Research
