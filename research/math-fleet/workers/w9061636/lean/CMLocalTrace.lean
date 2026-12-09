import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic

namespace BealFiveThree

/-- A Frobenius matrix conjugate to its negative in odd characteristic has trace zero. -/
theorem trace_zero_of_negative_conjugate {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (two : (2:K) ≠ 0) (A S T : Matrix ι ι K) (inverse : T*S=1)
    (twist : S*A*T = -A) : A.trace = 0 := by
  have cyc : (S*A*T).trace = A.trace := by
    rw [Matrix.trace_mul_comm (S*A) T, ← Matrix.mul_assoc, inverse, one_mul]
  have sign : A.trace = -A.trace := calc
    A.trace = (S*A*T).trace := cyc.symm
    _ = -A.trace := by rw [twist, Matrix.trace_neg]
  have twice : (2:K)*A.trace = 0 := by linear_combination sign
  exact (mul_eq_zero.mp twice).resolve_left two

/-- The trace at 2 in the cyclotomic CM case rules out an even Y. Together
with odd Z and the original signed equation it forces an even X. -/
theorem two_dvd_of_frobenius {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (two : (2:K) ≠ 0) {p : ℕ} {X Y Z : ℤ} (eqn : X^5+Y^3=Z^p) (oddZ : Odd Z)
    (A S T : Matrix ι ι K) (inverse : T*S=1) (twist : S*A*T = -A)
    (trace_on_even_Y : (2:ℤ) ∣ Y → A.trace = -1) : (2:ℤ) ∣ X := by
  have tr := trace_zero_of_negative_conjugate two A S T inverse twist
  have notY : ¬ (2:ℤ) ∣ Y := by
    intro divide
    have bad := trace_on_even_Y divide
    rw [tr] at bad
    exact (one_ne_zero : (1:K) ≠ 0) (by linear_combination bad)
  by_contra notX
  have odd_of_not_two (w : ℤ) (hw : ¬ (2:ℤ) ∣ w) : Odd w := by
    refine ⟨w/2, ?_⟩
    omega
  have sum_even := ((odd_of_not_two X notX).pow 5).add_odd ((odd_of_not_two Y notY).pow 3)
  rw [eqn] at sum_even
  obtain ⟨a,ha⟩ := sum_even
  obtain ⟨b,hb⟩ := oddZ.pow p
  omega

/-- For a split two-dimensional representation, vanishing traces at g and gh
identify the two characters at h. -/
theorem equal_characters_on_inertia {K G : Type*} [Field K] [Group G]
    (a b : G →* Kˣ) (g h : G) (at_g : (a g:K) + (b g:K) = 0)
    (at_gh : (a (g*h):K) + (b (g*h):K) = 0) : (a h:K) = (b h:K) := by
  have products : (a g:K)*(a h:K) + (b g:K)*(b h:K) = 0 := by
    simpa only [map_mul, Units.val_mul] using at_gh
  have factor : (a g:K) * ((a h:K) - (b h:K)) = 0 := by
    linear_combination products - (b h:K)*at_g
  exact sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_left (a g).ne_zero)

/-- An unramified quadratic self-twist, a split trace, and trivial inertia determinant
force the square of each inertia character to be 1. -/
theorem inertia_square_of_self_twist {K G : Type*} [Field K] [Group G]
    (two : (2:K) ≠ 0) (a b chi : G →* Kˣ) (g h : G)
    (unramified : (chi h:K) = 1) (inert : (chi g:K) = -1)
    (self_twist : ∀ x, (a x:K)+(b x:K) = (chi x:K)*((a x:K)+(b x:K)))
    (determinant : (a h:K)*(b h:K) = 1) : (a h:K)^2 = 1 ∧ (b h:K)^2 = 1 := by
  have vanish (x : G) (hx : (chi x:K) = -1) : (a x:K)+(b x:K)=0 := by
    have t := self_twist x
    rw [hx, neg_one_mul] at t
    have z : (2:K)*((a x:K)+(b x:K)) = 0 := by linear_combination t
    exact (mul_eq_zero.mp z).resolve_left two
  have gh : (chi (g*h):K) = -1 := by simp only [map_mul, Units.val_mul, unramified, inert, mul_one]
  have equal := equal_characters_on_inertia a b g h (vanish g inert) (vanish (g*h) gh)
  constructor
  · simpa only [sq, ← equal] using determinant
  · simpa only [sq, equal] using determinant

#print axioms trace_zero_of_negative_conjugate
#print axioms two_dvd_of_frobenius
#print axioms equal_characters_on_inertia
#print axioms inertia_square_of_self_twist
end BealFiveThree
