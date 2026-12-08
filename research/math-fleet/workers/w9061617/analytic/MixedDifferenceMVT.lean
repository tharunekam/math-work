import Mathlib

/-!
The continuous mean value theorem, iterated along different shifts.
Two final unit shifts give the second difference of an arbitrary
A-process correlation from a single derivative of the original phase.
-/

namespace Fleet687.ClassicalPairs
open Set

noncomputable def forwardDiff : List ℝ → (ℝ → ℝ) → ℝ → ℝ
  | [], f, x => f x
  | h::hs, f, x => forwardDiff hs f (x+h) - forwardDiff hs f x

private theorem forwardDiff_hasDerivAt (hs : List ℝ) {f d : ℝ → ℝ} {x : ℝ}
    (pos : ∀ h ∈ hs, 0<h) (der : ∀ y ∈ Icc x (x+hs.sum), HasDerivAt f (d y) y) :
    HasDerivAt (forwardDiff hs f) (forwardDiff hs d x) x := by
  induction hs generalizing x with
  | nil => exact der x (by simp)
  | cons h hs ih =>
    have hp := pos h (by simp)
    have hspos : ∀ t ∈ hs, 0<t := fun t ht ↦ pos t (by simp [ht])
    have here := ih (x:=x) hspos (fun y hy ↦ der y ⟨hy.1,by
      simp only [List.sum_cons]
      linarith [hy.2]⟩)
    have shifted := ih (x:=x+h) hspos (fun y hy ↦ der y ⟨by linarith [hy.1],by
      simp only [List.sum_cons]
      linarith [hy.2]⟩)
    simpa [forwardDiff, Function.comp_def] using
      (shifted.comp x ((hasDerivAt_id x).add_const h)).sub here

theorem forwardDiff_mean_value (hs : List ℝ) (F : ℕ → ℝ → ℝ) (x : ℝ)
    (pos : ∀ h ∈ hs, 0<h)
    (chain : ∀ n, n<hs.length → ∀ y ∈ Icc x (x+hs.sum), HasDerivAt (F n) (F (n+1) y) y) :
    ∃ y ∈ Icc x (x+hs.sum), forwardDiff hs (F 0) x = hs.prod * F hs.length y := by
  induction hs generalizing F x with
  | nil => exact ⟨x,by simp,by simp [forwardDiff]⟩
  | cons h hs ih =>
    have hp := pos h (by simp)
    have hspos : ∀ t ∈ hs, 0<t := fun t ht ↦ pos t (by simp [ht])
    have d0 (t : ℝ) (ht : t ∈ Icc x (x+h)) :
        HasDerivAt (forwardDiff hs (F 0)) (forwardDiff hs (F 1) t) t := by
      apply forwardDiff_hasDerivAt hs hspos
      intro y hy
      exact chain 0 (by simp) y ⟨ht.1.trans hy.1,by
        simp only [List.sum_cons]
        linarith [ht.2,hy.2]⟩
    obtain ⟨u,hu,slope⟩ := exists_hasDerivAt_eq_slope (forwardDiff hs (F 0))
      (forwardDiff hs (F 1)) (show x<x+h by linarith)
      (fun t ht ↦ (d0 t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ d0 t ⟨ht.1.le,ht.2.le⟩)
    have sub : Icc u (u+hs.sum) ⊆ Icc x (x+(h::hs).sum) := by
      intro y hy
      exact ⟨hu.1.le.trans hy.1,by simp only [List.sum_cons]; linarith [hy.2,hu.2]⟩
    obtain ⟨y,hy,inner⟩ := ih (fun n ↦ F (n+1)) u hspos (fun n hn y hy ↦
      chain (n+1) (by simpa using Nat.succ_lt_succ hn) y (sub hy))
    refine ⟨y,sub hy,?_⟩
    have step := (eq_div_iff (show x+h-x ≠ 0 by linarith)).mp slope
    simp only [forwardDiff,List.prod_cons,List.length_cons]
    change forwardDiff hs (F 1) u = hs.prod * F (hs.length+1) y at inner
    rw [← step,inner]
    ring

/-- Uniform bounds transfer from the kth derivative to every mixed finite difference. -/
theorem forwardDiff_magnitude (hs : List ℝ) (F : ℕ → ℝ → ℝ) (x : ℝ)
    (pos : ∀ h ∈ hs, 0<h)
    (chain : ∀ n, n<hs.length → ∀ y ∈ Icc x (x+hs.sum), HasDerivAt (F n) (F (n+1) y) y)
    {c C : ℝ} (bounds : ∀ y ∈ Icc x (x+hs.sum), c ≤ F hs.length y ∧ F hs.length y ≤ C) :
    hs.prod*c ≤ forwardDiff hs (F 0) x ∧ forwardDiff hs (F 0) x ≤ hs.prod*C := by
  obtain ⟨y,hy,eq⟩ := forwardDiff_mean_value hs F x pos chain
  have nn : 0 ≤ hs.prod := by
    clear eq hy chain bounds
    induction hs with
    | nil => simp
    | cons h hs ih =>
      exact mul_nonneg (pos h (by simp)).le (ih fun t ht ↦ pos t (by simp [ht]))
  rw [eq]
  exact ⟨mul_le_mul_of_nonneg_left (bounds y hy).1 nn,
         mul_le_mul_of_nonneg_left (bounds y hy).2 nn⟩

#print axioms forwardDiff_mean_value
#print axioms forwardDiff_magnitude
end Fleet687.ClassicalPairs
