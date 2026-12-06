import QuadraticResidual
import Mathlib.Data.Nat.Choose.Sum

/-! Odd inclusion-exclusion truncations and their errors for prime residue covers. -/

namespace Fleet687.Bonferroni

open Finset Nat

/-- The signed contribution from a site covered by m classes, retaining all
intersections through the odd order 2k+1. -/
def contribution (k m : ℕ) : ℤ :=
  ∑ j ∈ range (2 * k + 2), (-1 : ℤ) ^ j * (m.choose j : ℤ)

private theorem zero_hits (k : ℕ) : contribution k 0 = 1 := by
  unfold contribution
  rw [Finset.sum_eq_single 0]
  · norm_num
  · intro j _hj ne
    rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero ne)]
    simp
  · intro h
    exact False.elim (h (mem_range.mpr (by omega)))

/-- The loss in the odd truncation is nonnegative and is bounded by the
first omitted binomial moment. This includes the empty population. -/
theorem truncation_error (k m : ℕ) :
    0 ≤ (if m = 0 then 1 else 0 : ℤ) - contribution k m ∧
    (if m = 0 then 1 else 0 : ℤ) - contribution k m ≤ (m.choose (2*k+2) : ℤ) := by
  cases m with
  | zero => simp [zero_hits]
  | succ m =>
    have sign : (-1 : ℤ) ^ (2*k+1) = -1 := by simp [pow_succ, pow_mul]
    have exact_sum : contribution k (m+1) = - (m.choose (2*k+1) : ℤ) := by
      change (∑ j ∈ range ((2*k+1)+1), (-1 : ℤ)^j * ((m+1).choose j : ℤ)) = _
      rw [Int.alternating_sum_range_choose_eq_choose, sign, neg_one_mul]
    rw [exact_sum]
    simp only [Nat.succ_ne_zero, if_false, zero_sub, neg_neg]
    refine ⟨by positivity, ?_⟩
    rw [show 2*k+2 = (2*k+1)+1 by omega, Nat.choose_succ_succ', Nat.cast_add]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)

/-- Sum of the j-fold intersection counts, counted at each site. -/
def moment {α : Type*} (domain : Finset α) (hits : α → ℕ) (j : ℕ) : ℤ :=
  ∑ n ∈ domain, ((hits n).choose j : ℤ)

/-- Odd-order inclusion-exclusion gives a lower bound for the number of
surviving sites. The entire truncation error is at most the next moment. -/
theorem interval_sandwich {α : Type*} (domain : Finset α) (hits : α → ℕ) (k : ℕ) :
    let survivors : ℤ := ∑ n ∈ domain, if hits n = 0 then 1 else 0
    let lower : ℤ := ∑ j ∈ range (2*k+2), (-1 : ℤ)^j * moment domain hits j
    lower ≤ survivors ∧ survivors ≤ lower + moment domain hits (2*k+2) := by
  dsimp only
  have swap : (∑ j ∈ range (2*k+2), (-1 : ℤ)^j * moment domain hits j) =
      ∑ n ∈ domain, contribution k (hits n) := by
    simp only [moment, contribution, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [swap]
  constructor
  · apply Finset.sum_le_sum
    intro n _hn
    exact sub_nonneg.mp (truncation_error k (hits n)).1
  · unfold moment
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro n _hn
    have h := (truncation_error k (hits n)).2
    omega

/-- Number of distinct prime classes that hit n for the chosen assignment. -/
def hits (x : ℕ) (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  ((primesLE x).filter (fun p => n % p = a p % p)).card

/-- Positive odd-order inclusion-exclusion for every residue assignment rules
out a complete canonical cover of this length. -/
theorem Y_lt_of_positive_truncation {x H k : ℕ}
    (positive : ∀ a : ℕ → ℕ, 0 <
      ∑ j ∈ range (2*k+2), (-1 : ℤ)^j * moment (Icc 1 H) (hits x a) j) :
    Erdos687.Y x < H := by
  by_contra! long
  obtain ⟨a, cover⟩ := Fleet687.Quadratic.attained x
  have all_hit : ∀ n ∈ Icc 1 H, 0 < hits x a n := by
    intro n member
    obtain ⟨lo, hi⟩ := mem_Icc.mp member
    obtain ⟨p, small, prime, correct⟩ := cover n (mem_Icc.mpr ⟨lo, hi.trans long⟩)
    exact Finset.card_pos.mpr ⟨p, mem_filter.mpr ⟨mem_primesLE.mpr ⟨small, prime⟩, correct⟩⟩
  have none : (∑ n ∈ Icc 1 H, if hits x a n = 0 then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun n hn => if_neg (Nat.ne_of_gt (all_hit n hn))
  have lower := (interval_sandwich (Icc 1 H) (hits x a) k).1
  rw [none] at lower
  exact (not_lt_of_ge lower) (positive a)

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.truncation_error
#print axioms Fleet687.Bonferroni.interval_sandwich
#print axioms Fleet687.Bonferroni.Y_lt_of_positive_truncation
