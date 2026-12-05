import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! A punctured two-dimensional finite grid cannot be covered by too few
affine lines avoiding the origin. At critical size the top homogeneous product
may be removed if the kernels of the linear forms cover the whole grid. -/

open scoped BigOperators

namespace W38.GridPuncture

variable {F I : Type*} [Field F] [Fintype F]

private theorem grid_sum_homogeneous (T : Finset I) (u v : I → F) (a b : ℕ)
    (h : a + b + T.card < 2 * (Fintype.card F - 1)) :
    (∑ x : F, ∑ y : F, x^a * y^b * ∏ i ∈ T, (u i * x + v i * y)) = 0 := by
  classical
  induction T using Finset.induction_on generalizing a b with
  | empty =>
    simp only [Finset.card_empty, Nat.add_zero] at h
    simp only [Finset.prod_empty, mul_one, ← Finset.mul_sum, ← Finset.sum_mul]
    by_cases ha : a < Fintype.card F - 1
    · rw [FiniteField.sum_pow_lt_card_sub_one F a ha, zero_mul]
    · have hb : b < Fintype.card F - 1 := by omega
      rw [FiniteField.sum_pow_lt_card_sub_one F b hb, mul_zero]
  | @insert j T hj ih =>
    rw [Finset.card_insert_of_notMem hj] at h
    have ha := ih (a + 1) b (by omega)
    have hb := ih a (b + 1) (by omega)
    have he (x y : F) :
        x^a * y^b * (∏ i ∈ insert j T, (u i*x + v i*y)) =
          u j * (x^(a+1) * y^b * ∏ i ∈ T, (u i*x + v i*y)) +
          v j * (x^a * y^(b+1) * ∏ i ∈ T, (u i*x + v i*y)) := by
      rw [Finset.prod_insert hj, pow_succ, pow_succ]
      ring
    simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [ha, hb, mul_zero, mul_zero, zero_add]

private theorem exists_avoiding_of_critical (T : Finset I) (u v : I → F)
    (hsize : T.card ≤ 2 * (Fintype.card F - 1))
    (hcritical : T.card = 2 * (Fintype.card F - 1) →
      ∀ x y : F, (∏ i ∈ T, (u i*x + v i*y)) = 0) :
    ∃ x y : F, (x ≠ 0 ∨ y ≠ 0) ∧ ∀ i ∈ T, u i*x + v i*y ≠ 1 := by
  classical
  let P (x y : F) := ∏ i ∈ T, (1 - (u i*x + v i*y))
  let H (U : Finset I) (x y : F) := (-1 : F) ^ U.card * ∏ i ∈ U, (u i*x + v i*y)
  have hexpand (x y : F) : P x y = ∑ U ∈ T.powerset, H U x y := by
    simpa only [P, H, Finset.prod_const_one, mul_one] using
      Finset.prod_sub (fun _ : I => (1 : F)) (fun i => u i*x + v i*y) T
  have hzero (U : Finset I) (hU : U ∈ T.powerset) : (∑ x : F, ∑ y : F, H U x y) = 0 := by
    have hsub := Finset.mem_powerset.mp hU
    by_cases hlt : U.card < 2 * (Fintype.card F - 1)
    · have hh := grid_sum_homogeneous U u v 0 0 (by simpa only [Nat.zero_add] using hlt)
      simp only [pow_zero, one_mul] at hh
      dsimp only [H]
      simp_rw [← Finset.mul_sum]
      rw [hh, mul_zero]
    · have hcard := Finset.card_le_card hsub
      have he := Finset.eq_of_subset_of_card_le hsub (by omega)
      subst U
      have ht := hcritical (by omega)
      simp only [H, ht, mul_zero, Finset.sum_const_zero]
  have hsum : (∑ x : F, ∑ y : F, P x y) = 0 := by
    calc
      _ = ∑ x : F, ∑ U ∈ T.powerset, ∑ y : F, H U x y := by
        apply Finset.sum_congr rfl
        intro x _
        simp_rw [hexpand]
        rw [Finset.sum_comm]
      _ = ∑ U ∈ T.powerset, ∑ x : F, ∑ y : F, H U x y := Finset.sum_comm
      _ = 0 := Finset.sum_eq_zero hzero
  by_contra! hnone
  have hvalue (x y : F) : P x y = if x = 0 then (if y = 0 then 1 else 0) else 0 := by
    by_cases hx : x = 0
    · subst x
      by_cases hy : y = 0
      · subst y; simp [P]
      · obtain ⟨i, hi, he⟩ := hnone 0 y (Or.inr hy)
        have hP : P 0 y = 0 := Finset.prod_eq_zero hi (sub_eq_zero.mpr he.symm)
        simp [hP, hy]
    · obtain ⟨i, hi, he⟩ := hnone x y (Or.inl hx)
      have hP : P x y = 0 := Finset.prod_eq_zero hi (sub_eq_zero.mpr he.symm)
      simp [hP, hx]
  have hone : (∑ x : F, ∑ y : F, P x y) = 1 := by
    simp_rw [hvalue]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
  exact zero_ne_one (hsum.symm.trans hone)

/-- At critical size the top homogeneous product vanishes when at least one
of the linear forms annihilates every vector. -/
theorem exists_avoiding_linear_forms (T : Finset I) (u v : I → F)
    (hsize : T.card ≤ 2 * (Fintype.card F - 1))
    (hdir : ∀ x y : F, (∏ i ∈ T, (u i*x + v i*y)) = 0) :
    ∃ x y : F, (x ≠ 0 ∨ y ≠ 0) ∧ ∀ i ∈ T, u i*x + v i*y ≠ 1 :=
  exists_avoiding_of_critical T u v hsize (fun _ => hdir)

/-- Strictly fewer than 2(q-1) affine lines of this form never cover the punctured grid. -/
theorem exists_avoiding_linear_forms_of_lt (T : Finset I) (u v : I → F)
    (hsize : T.card < 2 * (Fintype.card F - 1)) :
    ∃ x y : F, (x ≠ 0 ∨ y ≠ 0) ∧ ∀ i ∈ T, u i*x + v i*y ≠ 1 :=
  exists_avoiding_of_critical T u v hsize.le (fun he => (hsize.ne he).elim)

end W38.GridPuncture
