module

prelude
public import Init.Data.Nat.Lemmas
public import Init.Data.Int.Pow
public import Init.Omega

@[expose] public section
namespace A154258.Multiplicity.Core

/-- Taking integer base-two logarithms converts the binomial row bound into
an explicit prime count at an exact power of two. -/
theorem dyadic_count_of_binomial_bound (m q : Nat)
    (h : 2^(2^m) ≤ (2^m+1)*(2^m)^q) : 2^m ≤ (q+2)*m+1 := by
  have hpos : 0 < 2^m := Nat.pow_pos (by decide)
  have hstep : 2^m+1 ≤ 2^(m+1) := by
    rw [Nat.pow_succ 2 m]
    omega
  have hh : 2^(2^m) ≤ 2^((m+1)+(m*q)) := by
    rw [Nat.pow_add 2 (m+1) (m*q),Nat.pow_mul 2 m q]
    exact Nat.le_trans h (Nat.mul_le_mul_right _ hstep)
  have hn := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh
  rw [Nat.add_mul,Nat.mul_comm q m]
  omega

end A154258.Multiplicity.Core

#print axioms A154258.Multiplicity.Core.dyadic_count_of_binomial_bound
