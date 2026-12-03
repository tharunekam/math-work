import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Discrete put decomposition and coefficientwise two-put sufficient criterion
for the top-block operation in MO 121687. The signed law is a finite list of
weighted atoms; no positivity assumption is made on its individual masses. -/

namespace MO121687.TopHinge

open Finset

private theorem hockey (a k : ℕ) :
    ∑ j ∈ range a, j.choose k = a.choose (k+1) := by
  induction a with
  | zero => simp
  | succ a ih => rw [sum_range_succ, ih, Nat.choose_succ_succ']; omega

private theorem choose_calls (M a k : ℕ) (ha : a ≤ M) :
    ∑ j ∈ range M, j.choose k * (a - (j+1)) = a.choose (k+2) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have inc (j : ℕ) : a+1-(j+1) = a-(j+1) + (if j<a then 1 else 0) := by
      split <;> omega
    simp_rw [inc, Nat.mul_add, mul_ite, mul_one, mul_zero]
    rw [sum_add_distrib, ih (by omega)]
    have cut : (∑ j ∈ range M, if j<a then j.choose k else 0) = ∑ j ∈ range a, j.choose k := by
      rw [← sum_filter]
      congr 1
      ext j
      simp only [mem_filter, mem_range]
      omega
    rw [cut, hockey]
    exact (Nat.add_comm _ _).trans (Nat.choose_succ_succ' a (k+1)).symm

/-- Second-difference weight with explicit zero extension. This extension is
needed at k=0, where a truncated natural subtraction alone would give one. -/
def hingeWeight (L k j : ℕ) : ℕ := if j < L then (L-1-j).choose k else 0

theorem hingeWeight_mono (k j : ℕ) : Monotone fun L => hingeWeight L k j := by
  intro L L' h
  change hingeWeight L k j ≤ hingeWeight L' k j
  unfold hingeWeight
  split_ifs with hj hj' hj'
  · exact Nat.choose_le_choose _ (by omega)
  · omega
  · exact Nat.zero_le _
  · rfl

/-- Write a degree-(k+2) binomial as a positive sum of puts (j-c)₊.
The common strike bound J may exceed the local upper occupancy L. -/
theorem choose_puts (J L c k : ℕ) (hL : L ≤ J) :
    (L-c).choose (k+2) = ∑ j ∈ range J, hingeWeight L k j * (j-c) := by
  have h := (choose_calls L (L-c) k (Nat.sub_le _ _)).symm
  rw [← sum_range_reflect (fun j => j.choose k * ((L-c)-(j+1))) L] at h
  calc
    _ = ∑ j ∈ range L, hingeWeight L k j * (j-c) := by
      rw [h]
      apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      simp only [hingeWeight, if_pos hj']
      congr 1
      omega
    _ = _ := by
      apply sum_subset_zero_on_sdiff (range_mono hL)
      · intro j hj
        have hn : ¬ j < L := by simpa using (mem_sdiff.mp hj).2
        simp [hingeWeight, hn]
      · intro j hj
        rfl

section Linear

variable {K : Type*} [CommSemiring K]
variable {ι : Type*}

/-- Signed mass can be encoded in a ring; the identity itself only uses
the semiring operations. The atom labels need not be distinct. -/
def put (s : Finset ι) (w : ι → K) (atom : ι → ℕ) (j : ℕ) : K :=
  ∑ t ∈ s, w t * (↑(j-atom t) : K)

/-- The weighted binomial coefficient at a top-gap degree. -/
def gain (s : Finset ι) (w : ι → K) (atom : ι → ℕ) (L d : ℕ) : K :=
  ∑ t ∈ s, w t * ((L-atom t).choose d : K)

theorem gain_eq_puts (s : Finset ι) (w : ι → K) (atom : ι → ℕ) (J L k : ℕ)
    (hL : L ≤ J) :
    gain s w atom L (k+2) =
      ∑ j ∈ range J, (hingeWeight L k j : K) * put s w atom j := by
  classical
  unfold gain put
  simp_rw [choose_puts J L _ k hL, Nat.cast_sum, Nat.cast_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro t ht
  ring

end Linear

section Order

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {X I : Type*} [Preorder X]

/-- Nonnegative sums against the first two puts for every increasing test,
and pointwise nonnegativity at later strikes, imply all degree ≥ 2 gains. -/
theorem gain_nonneg_of_two_puts (grid : Finset X) (atoms : Finset I)
    (w f : X → K) (mass : X → I → K) (atom : X → I → ℕ)
    (L : X → ℕ) (J k : ℕ) (bound : ∀ x ∈ grid, L x ≤ J)
    (hL : Monotone L) (hw : ∀ x ∈ grid, 0 ≤ w x)
    (hf : ∀ x, 0 ≤ f x) (hfm : Monotone f)
    (h12 : ∀ j ∈ ({1,2} : Finset ℕ), ∀ H : X → K,
      (∀ x, 0 ≤ H x) → Monotone H →
      0 ≤ ∑ x ∈ grid, w x * H x * put atoms (mass x) (atom x) j)
    (hrest : ∀ x ∈ grid, ∀ j, 3 ≤ j → 0 ≤ put atoms (mass x) (atom x) j) :
    0 ≤ ∑ x ∈ grid, w x * f x * gain atoms (mass x) (atom x) (L x) (k+2) := by
  classical
  have expand : (∑ x ∈ grid, w x * f x * gain atoms (mass x) (atom x) (L x) (k+2)) =
      ∑ j ∈ range J, ∑ x ∈ grid,
        w x * (f x * (hingeWeight (L x) k j : K)) * put atoms (mass x) (atom x) j := by
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    rw [gain_eq_puts _ _ _ _ _ _ (bound x hx), mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [expand]
  apply sum_nonneg
  intro j hj
  by_cases hsmall : j = 1 ∨ j = 2
  · apply h12 j (by simpa using hsmall)
    · intro x
      exact mul_nonneg (hf x) (Nat.cast_nonneg _)
    · intro x y hxy
      exact mul_le_mul (hfm hxy) (by exact_mod_cast hingeWeight_mono k j (hL hxy))
        (Nat.cast_nonneg _) (hf _)
  · apply sum_nonneg
    intro x hx
    by_cases hz : j = 0
    · subst j
      simp [put]
    · exact mul_nonneg (mul_nonneg (hw x hx) (mul_nonneg (hf x) (Nat.cast_nonneg _)))
        (hrest x hx j (by omega))

end Order

end MO121687.TopHinge

#print axioms MO121687.TopHinge.choose_puts
#print axioms MO121687.TopHinge.gain_eq_puts
#print axioms MO121687.TopHinge.gain_nonneg_of_two_puts
