import Mathlib

/-! Scalar counting lemmas for the order-fifteen degree-four exclusion.
The geometric coverage and uniqueness hypotheses are established separately
in ORDER-FIFTEEN-DEGREE-FOUR.md. -/
namespace MO364725.Resume.RankFifteenDegreeFour

theorem two_exception_slots (e one two : ℕ)
    (he : 16 ≤ e) (hslots : e + one ≤ 18) (htwo : two ≤ 3) :
    one + two ≤ 5 := by omega

theorem two_exception_no_double (e both other : ℕ)
    (he : 16 ≤ e) (hslots : e + other ≤ 18) (hb : both ≤ 1) :
    both + other ≤ 3 := by omega

theorem three_exception_few_double (one two high : ℕ)
    (hone : one ≤ 1) (htwo : two ≤ 3) (hhigh : high ≤ 1) :
    one + two + high ≤ 5 := by omega

theorem three_exception_zero_double (one high : ℕ)
    (hone : one ≤ 3) (hhigh : high ≤ 1) : one + high ≤ 4 := by omega

theorem three_exception_high_impossible (two high : ℕ)
    (htwo : 6 ≤ two) (hhigh : 1 ≤ high) : 7 ≤ two + high := by omega

theorem six_coface_coverage (single double triple : ℕ)
    (hsize : single + double + triple = 6)
    (hinc : single + 2*double + 3*triple = 9)
    (htriple : triple = 0) : single = 3 ∧ double = 3 := by omega

theorem six_coface_coverage_contradiction (single double covered : ℕ)
    (hs : single = 3) (hd : double = 3)
    (hneed : 2*single + double ≤ covered) (hcap : covered ≤ 8) :
    False := by omega

theorem sparse_pivot_det_step (x y d : ℤ)
    (hx : |x| ≤ 64) (hy : |y| ≤ 64) (h : d = x + y) :
    |d| ≤ 128 := by
  rw [h]
  exact le_trans (abs_add_le x y) (by omega)

#print axioms two_exception_slots
#print axioms two_exception_no_double
#print axioms three_exception_few_double
#print axioms three_exception_zero_double
#print axioms three_exception_high_impossible
#print axioms six_coface_coverage
#print axioms six_coface_coverage_contradiction
#print axioms sparse_pivot_det_step
end MO364725.Resume.RankFifteenDegreeFour
