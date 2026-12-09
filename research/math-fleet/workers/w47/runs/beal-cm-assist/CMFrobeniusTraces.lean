import CMLocalTrace
import FreyAtTwo

namespace BealFiveThree
namespace FreyAtTwo

/-- Equal first two power sums with a repeated trace force both traces equal to it.
The identity works over every field of characteristic different from two. -/
theorem two_trace_rigidity {K : Type*} [Field K] (two_ne : (2:K) ≠ 0) {a b c : K}
    (sum : a+b=2*c) (squares : a^2+b^2=2*c^2) : a=c ∧ b=c := by
  have double : (2:K)*(a-c)^2 = 0 := by
    linear_combination (a-b-2*c)*sum + squares
  have zero := (mul_eq_zero.mp double).resolve_left two_ne
  have first : a=c := by
    by_contra h
    exact (pow_ne_zero 2 (sub_ne_zero.mpr h)) zero
  exact ⟨first, by linear_combination sum - first⟩

/-- The actual two field counts determine the two Frobenius traces in the even-Y case. -/
theorem even_Y_traces {K : Type*} [Field K] (two_ne : (2:K) ≠ 0) {a b : K}
    (first : 5-(a+b) = (Fintype.card (Points BinaryFour true):K))
    (second : 17-((a^2-8)+(b^2-8)) = (Fintype.card (Points BinarySixteen true):K)) :
    a = -1 ∧ b = -1 := by
  rw [canonical_four.1] at first
  rw [canonical_sixteen.1] at second
  norm_num only [Nat.cast_ofNat] at first second
  exact two_trace_rigidity two_ne (by linear_combination -first) (by linear_combination -second)

/-- The analogous conclusion in the even-X case. -/
theorem even_X_traces {K : Type*} [Field K] (two_ne : (2:K) ≠ 0) {a b : K}
    (first : 5-(a+b) = (Fintype.card (Points BinaryFour false):K))
    (second : 17-((a^2-8)+(b^2-8)) = (Fintype.card (Points BinarySixteen false):K)) :
    a = 0 ∧ b = 0 := by
  rw [canonical_four.2] at first
  rw [canonical_sixteen.2] at second
  norm_num only [Nat.cast_ofNat] at first second
  exact two_trace_rigidity two_ne (by linear_combination -first) (by linear_combination -second)

/-- For a cyclotomic self-twist the counted special fibres and the two trace identities
suffice for the divisibility by 2 required in the registered signed configuration. -/
theorem two_dvd_from_local_counts {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (two_ne : (2:K) ≠ 0) {p : ℕ} {X Y Z : ℤ} (eqn : X^5+Y^3=Z^p) (oddZ : Odd Z)
    (A S T : Matrix ι ι K) (inverse : T*S=1) (twist : S*A*T = -A)
    (conjugate : K)
    (first : (2:ℤ) ∣ Y → 5-(A.trace+conjugate) = (Fintype.card (Points BinaryFour true):K))
    (second : (2:ℤ) ∣ Y → 17-((A.trace^2-8)+(conjugate^2-8)) =
      (Fintype.card (Points BinarySixteen true):K)) : (2:ℤ) ∣ X :=
  two_dvd_of_frobenius two_ne eqn oddZ A S T inverse twist
    (fun h => (even_Y_traces two_ne (first h) (second h)).1)

#print axioms two_trace_rigidity
#print axioms even_Y_traces
#print axioms even_X_traces
#print axioms two_dvd_from_local_counts
end FreyAtTwo
end BealFiveThree
