module

prelude
public import PeriodicHeavy

@[expose] public section
namespace A154258.Multiplicity.Core

theorem additive_quarter_budget (S P r : Nat) (hS : 0<S) (hP : 0<P) :
    r*((S*P)/(4*r)) + (P/4)*S < S*P := by
  let k := (S*P)/(4*r)
  let b := P/4
  have hx := Nat.div_mul_le_self (S*P) (4*r)
  have hy := Nat.mul_le_mul_left S (Nat.div_mul_le_self P 4)
  change k*(4*r) ≤ S*P at hx
  change S*(b*4) ≤ S*P at hy
  have he : k*(4*r) = 4*(r*k) := by rw [Nat.mul_left_comm k 4 r,Nat.mul_comm k r]
  have he' : S*(b*4) = 4*(b*S) := by rw [Nat.mul_comm S (b*4),Nat.mul_comm b 4,Nat.mul_assoc]
  rw [he] at hx
  rw [he'] at hy
  have hpos := Nat.mul_pos hS hP
  change r*k+b*S < S*P
  omega

theorem rowLimit_add (T s t n m : Nat) :
    rowLimit T s t (n+m) + rowLimit T s t 0 = rowLimit T s t n + rowLimit T s t m := by
  simp only [rowLimit,colLimit,Nat.mul_add,Nat.mul_zero,Nat.zero_add]
  omega

/-- The constant depends only on the residue-class data, so for
N logarithmic in the scale the constructed shifts are sublinear. -/
theorem rowLimit_bound (T s t N : Nat) :
    rowLimit T s t N + 1 ≤ (rowLimit T s t 1+1)*(N+1) := by
  induction N with
  | zero =>
    simp only [Nat.zero_add,Nat.mul_one]
    simp only [rowLimit,colLimit,Nat.mul_add,Nat.mul_zero,Nat.mul_one,Nat.zero_add,Nat.add_zero]
    omega
  | succ N ih =>
    have h := rowLimit_add T s t N 1
    change rowLimit T s t (N+1)+1 ≤ (rowLimit T s t 1+1)*((N+1)+1)
    rw [Nat.mul_succ]
    omega

theorem square_shift_scale (T s t N m : Nat)
    (h : 2*((rowLimit T s t 1+1)*(N+1)) ≤ m) :
    (2^(rowLimit T s t N+1))^2 ≤ 2^m := by
  rw [← Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have := rowLimit_bound T s t N
  omega

end A154258.Multiplicity.Core

#print axioms A154258.Multiplicity.Core.additive_quarter_budget
#print axioms A154258.Multiplicity.Core.rowLimit_bound
#print axioms A154258.Multiplicity.Core.square_shift_scale
