module
prelude
public import Init.Omega
public import Init.Data.AC
public import Init.Data.Int.Pow
public import Init.Data.Nat.Lemmas

public section
namespace DenseSidon.DyadicEnergy

/-- Prefix of the finite sequence, including its zeroth term. -/
def partialSum (a : Nat → Nat) : Nat → Nat
  | 0 => a 0
  | n + 1 => partialSum a n + a (n + 1)

/-- The integer numerator of the weighted second moment through level n. -/
def moment (a : Nat → Nat) : Nat → Nat
  | 0 => (a 0)^2
  | n + 1 => 4 * moment a n + (partialSum a (n + 1))^2

private theorem two_copies_sq (a b : Nat) :
    2 * (a + b)^2 ≤ 4 * a^2 + 4 * b^2 := by
  have extend (x z : Nat) :
      2 * (x + (x + z))^2 ≤ 4 * x^2 + 4 * (x + z)^2 := by
    simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_comm z x]
    omega
  cases Nat.le_total a b with
  | inl h =>
    have h' := extend a (b - a)
    simpa only [Nat.add_sub_of_le h] using h'
  | inr h =>
    have h' := extend b (a - b)
    rw [Nat.add_sub_of_le h, Nat.add_comm b a, Nat.add_comm (4*b^2) (4*a^2)] at h'
    exact h'

/-- An integer-valued dyadic Hardy inequality.  The jth increment a j has
squared size at most 4^j times its local energy e j. -/
theorem dyadic_moment (a e : Nat → Nat)
    (localBound : ∀ j, (a j)^2 ≤ 4^j * e j) (r : Nat) :
    moment a r + (partialSum a r)^2 ≤ 4^(r+1) * partialSum e r := by
  induction r with
  | zero =>
    have h := localBound 0
    simp only [Nat.pow_zero, Nat.one_mul] at h
    simp only [moment, partialSum, Nat.zero_add, Nat.pow_one]
    omega
  | succ r ih =>
    have h := two_copies_sq (partialSum a r) (a (r+1))
    have hs := Nat.mul_le_mul_left 4 ih
    have ht := Nat.mul_le_mul_left 4 (localBound (r+1))
    rw [Nat.mul_add] at hs
    have hm : 4^(r+1+1) = 4*4^(r+1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    simp only [moment, partialSum, hm, Nat.mul_add, Nat.mul_assoc]
    omega

/-- Each of r+1 simultaneous partialSum lower bounds pays its own share of the
remaining energy. All exponents and comparisons are in the natural numbers. -/
theorem simultaneous_cost (a : Nat → Nat) (m : Nat)
    (h : ∀ j, m * 4^j ≤ (partialSum a j)^2) (r : Nat) :
    (r+1) * (m * 4^r) ≤ moment a r := by
  induction r with
  | zero =>
    simpa only [Nat.pow_zero, Nat.mul_one, Nat.zero_add, Nat.one_mul, moment, partialSum] using h 0
  | succ r ih =>
    have hp := h (r+1)
    have hi := Nat.mul_le_mul_left 4 ih
    rw [moment]
    calc
      (r+1+1) * (m * 4^(r+1)) = 4 * ((r+1) * (m * 4^r)) + m * 4^(r+1) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.pow_succ]
        ac_rfl
      _ ≤ 4 * moment a r + (partialSum a (r+1))^2 := Nat.add_le_add hi hp

#print axioms dyadic_moment
#print axioms simultaneous_cost
end DenseSidon.DyadicEnergy
