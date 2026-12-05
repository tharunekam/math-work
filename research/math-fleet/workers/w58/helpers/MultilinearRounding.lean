import Mathlib

/-! Coordinate rounding for real-valued functions on a finite unit cube. -/

open scoped BigOperators

namespace MathFleet.W58.MultilinearRounding

variable {ι : Type*} [DecidableEq ι]

def InUnitCube (x : ι → ℝ) : Prop := ∀ i, x i ∈ Set.Icc 0 1

/-- Interpolation is required only on the unit cube, including its boundary. -/
def Interpolates (F : (ι → ℝ) → ℝ) : Prop :=
  ∀ x, InUnitCube x → ∀ i (t : ℝ), t ∈ Set.Icc 0 1 →
    F (Function.update x i t) =
      (1-t) * F (Function.update x i 0) + t * F (Function.update x i 1)

private theorem choose_endpoint (F : (ι → ℝ) → ℝ) (hF : Interpolates F)
    (x : ι → ℝ) (hx : InUnitCube x) (i : ι) :
    ∃ b : ℝ, (b = 0 ∨ b = 1) ∧ F x ≤ F (Function.update x i b) := by
  have hself : Function.update x i (x i) = x := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [Function.update, h]
  have he := hF x hx i (x i) (hx i)
  rw [hself] at he
  rcases le_total (F (Function.update x i 0)) (F (Function.update x i 1)) with h | h
  · refine ⟨1, Or.inr rfl, ?_⟩
    nlinarith only [he, mul_nonneg (sub_nonneg.mpr (hx i).2) (sub_nonneg.mpr h)]
  · refine ⟨0, Or.inl rfl, ?_⟩
    nlinarith only [he, mul_nonneg (hx i).1 (sub_nonneg.mpr h)]

private theorem round_finset (F : (ι → ℝ) → ℝ) (hF : Interpolates F) (s : Finset ι) :
    ∀ x : ι → ℝ, InUnitCube x → ∃ y : ι → ℝ,
      InUnitCube y ∧ (∀ j ∈ s, y j = 0 ∨ y j = 1) ∧ F x ≤ F y := by
  induction s using Finset.induction_on with
  | empty =>
    intro x hx
    exact ⟨x, hx, by simp, le_rfl⟩
  | @insert i s _ ih =>
    intro x hx
    obtain ⟨z, hz, hs, hle⟩ := ih x hx
    obtain ⟨b, hb, hstep⟩ := choose_endpoint F hF z hz i
    refine ⟨Function.update z i b, ?_, ?_, hle.trans hstep⟩
    · intro j
      by_cases h : j = i
      · subst j
        rcases hb with rfl | rfl <;> simp
      · simpa [Function.update, h] using hz j
    · intro j hj
      rcases Finset.mem_insert.mp hj with h | h
      · subst j
        simpa using hb
      · by_cases hji : j = i
        · subst j
          simpa using hb
        · simpa [Function.update, hji] using hs j h

/-- Every point is dominated by a vertex, including for the empty coordinate type. -/
theorem exists_binary_ge [Fintype ι] (F : (ι → ℝ) → ℝ) (hF : Interpolates F)
    (x : ι → ℝ) (hx : InUnitCube x) :
    ∃ y : ι → ℝ, (∀ i, y i = 0 ∨ y i = 1) ∧ F x ≤ F y := by
  obtain ⟨y, _, hy, hle⟩ := round_finset F hF Finset.univ x hx
  exact ⟨y, fun i => hy i (Finset.mem_univ i), hle⟩

/-- The chosen vertex as a subset of coordinates, ready to use as an edge set. -/
theorem exists_subset_ge_constant [Fintype ι] (F : (ι → ℝ) → ℝ)
    (hF : Interpolates F) (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    ∃ A : Finset ι, F (fun _ => t) ≤ F (fun i => if i ∈ A then 1 else 0) := by
  classical
  obtain ⟨y, hy, hle⟩ := exists_binary_ge F hF (fun _ => t) (fun _ => ht)
  let A := Finset.univ.filter fun i => y i = 1
  refine ⟨A, ?_⟩
  have hA : (fun i => if i ∈ A then (1 : ℝ) else 0) = y := by
    funext i
    rcases hy i with h | h <;> simp [A, h]
  rw [hA]
  exact hle

private theorem prod_update_not_mem (U : Finset ι) (x : ι → ℝ) (i : ι)
    (hi : i ∉ U) (b : ℝ) :
    (∏ j ∈ U, Function.update x i b j) = ∏ j ∈ U, x j := by
  apply Finset.prod_congr rfl
  intro j hj
  have hji : j ≠ i := fun h => hi (h ▸ hj)
  simp [Function.update, hji]

theorem monomial_interpolates (U : Finset ι) :
    Interpolates (fun x : ι → ℝ => ∏ j ∈ U, x j) := by
  intro x _ i t _
  by_cases hi : i ∈ U
  · have factor (b : ℝ) :
        (∏ j ∈ U, Function.update x i b j) = b * ∏ j ∈ U.erase i, x j := by
      calc
        (∏ j ∈ U, Function.update x i b j) =
            ∏ j ∈ insert i (U.erase i), Function.update x i b j := by
                rw [Finset.insert_erase hi]
        _ = b * ∏ j ∈ U.erase i, x j := by
          rw [Finset.prod_insert (by simp : i ∉ U.erase i),
              prod_update_not_mem (U.erase i) x i (by simp) b]
          simp
    change (∏ j ∈ U, Function.update x i t j) =
      (1-t) * (∏ j ∈ U, Function.update x i 0 j) + t * (∏ j ∈ U, Function.update x i 1 j)
    rw [factor t, factor 0, factor 1]
    ring
  · change (∏ j ∈ U, Function.update x i t j) =
      (1-t) * (∏ j ∈ U, Function.update x i 0 j) + t * (∏ j ∈ U, Function.update x i 1 j)
    simp only [prod_update_not_mem U x i hi]
    ring

/-- Real coefficients may have either sign and the supports may repeat. -/
theorem weighted_sum_interpolates {κ : Type*} (terms : Finset κ)
    (a : κ → ℝ) (support : κ → Finset ι) :
    Interpolates (fun x : ι → ℝ => ∑ k ∈ terms, a k * ∏ j ∈ support k, x j) := by
  intro x hx i t ht
  calc
    (∑ k ∈ terms, a k * ∏ j ∈ support k, Function.update x i t j) =
        ∑ k ∈ terms, ((1-t) * (a k * ∏ j ∈ support k, Function.update x i 0 j) +
                       t * (a k * ∏ j ∈ support k, Function.update x i 1 j)) := by
          apply Finset.sum_congr rfl
          intro k _
          have hm := monomial_interpolates (support k) x hx i t ht
          change (∏ j ∈ support k, Function.update x i t j) =
            (1-t) * (∏ j ∈ support k, Function.update x i 0 j) +
            t * (∏ j ∈ support k, Function.update x i 1 j) at hm
          rw [hm]
          ring
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]

#print axioms exists_binary_ge
#print axioms exists_subset_ge_constant
#print axioms monomial_interpolates
#print axioms weighted_sum_interpolates

end MathFleet.W58.MultilinearRounding
