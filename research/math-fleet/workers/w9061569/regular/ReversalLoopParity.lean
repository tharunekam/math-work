import Mathlib

open scoped BigOperators

namespace Erdos552

/-- In characteristic two, a symmetric double sum is its diagonal sum. -/
theorem reversal_diagonal_sum {ι : Type*} [DecidableEq ι]
    (f : ι → ι → ZMod 2) (hs : ∀ i j, f i j = f j i) (s : Finset ι) :
    (∑ i ∈ s, ∑ j ∈ s, f i j) = ∑ i ∈ s, f i i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, Finset.sum_add_distrib]
    have hc : (∑ i ∈ s, f i a) = ∑ i ∈ s, f a i := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hs i a
    rw [hc, ih]
    have hz : (∑ i ∈ s, f a i) + (∑ i ∈ s, f a i) = 0 := by
      rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
    linear_combination hz

/-- The diagonal of the cube of a symmetric binary matrix is the
matrix times its diagonal vector. -/
theorem reversal_cube_diagonal {ι : Type*} [Fintype ι]
    (C : ι → ι → ZMod 2) (hs : ∀ i j, C i j = C j i) (v : ι) :
    (∑ i, ∑ j, C v i * C i j * C j v) = ∑ i, C v i * C i i := by
  classical
  have hf : ∀ i j, C v i * C i j * C j v = C v j * C j i * C i v := by
    intro i j
    rw [hs j v, hs i v, hs j i]
    ring
  rw [reversal_diagonal_sum _ hf Finset.univ]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hs i v]
  have hbin : ∀ a : ZMod 2, a * a = a := by decide
  calc
    C v i * C i i * C v i = (C v i * C v i) * C i i := by ring
    _ = C v i * C i i := by rw [hbin]

/-- The quotient square and incidence transfer force its cube to have
the same diagonal as the quotient itself. -/
theorem reversal_cube_transfer {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (C : ι → ι → ZMod 2) (M : ι → κ → ZMod 2)
    (S : κ → κ → ZMod 2)
    (hsq : ∀ i j, (∑ a, C i a * C a j) =
      (if i = j then 1 else 0) + ∑ a, M i a * M j a)
    (htr : ∀ i a, (∑ j, C i j * M j a) = ∑ b, M i b * S b a)
    (hs : ∀ a b, S a b = S b a) (hd : ∀ a, S a a = 0) (v : ι) :
    (∑ i, ∑ j, C v i * C i j * C j v) = C v v := by
  classical
  have h0 : (∑ i, C v i * (if i = v then 1 else 0)) = C v v := by
    simp [mul_ite]
  have h1 : (∑ a, ∑ b, M v b * S b a * M v a) = 0 := by
    have hsym : ∀ a b, M v b * S b a * M v a = M v a * S a b * M v b := by
      intro a b
      rw [hs b a]
      ring
    rw [reversal_diagonal_sum _ hsym Finset.univ]
    simp [hd]
  calc
    (∑ i, ∑ j, C v i * C i j * C j v) =
        ∑ i, C v i * (∑ j, C i j * C j v) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = ∑ i, C v i * ((if i = v then 1 else 0) + ∑ a, M i a * M v a) := by
      simp_rw [hsq]
    _ = C v v + ∑ a, (∑ i, C v i * M i a) * M v a := by
      simp only [mul_add, Finset.sum_add_distrib, h0]
      congr 1
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = C v v + ∑ a, (∑ b, M v b * S b a) * M v a := by
      simp_rw [htr]
    _ = C v v := by
      simp only [Finset.sum_mul, h1, add_zero]

/-- A unique loop is isolated whenever the two cube-diagonal identities
hold. This is the final modular contradiction for the one-hole packing. -/
theorem reversal_unique_loop_isolated {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : ι → ι → ZMod 2) (hs : ∀ i j, C i j = C j i)
    (e v : ι) (hl : ∀ i, C i i = if i = e then 1 else 0)
    (hc : (∑ i, ∑ j, C v i * C i j * C j v) = C v v)
    (hv : v ≠ e) : C v e = 0 := by
  classical
  rw [reversal_cube_diagonal C hs v] at hc
  have hsum : (∑ i, C v i * C i i) = C v e := by
    simp [hl, mul_ite]
  rw [hsum, hl v, if_neg hv] at hc
  exact hc

end Erdos552

#print axioms Erdos552.reversal_diagonal_sum
#print axioms Erdos552.reversal_cube_diagonal
#print axioms Erdos552.reversal_cube_transfer
#print axioms Erdos552.reversal_unique_loop_isolated
