import BoxSingleDiagonalCore

open Finset
open scoped BigOperators

namespace E138Regularity.Higher

private def flipLabel {ι : Type*} [DecidableEq ι] (i : ι) : (ι → Bool) ≃ (ι → Bool) where
  toFun a j := if j=i then !(a j) else a j
  invFun a j := if j=i then !(a j) else a j
  left_inv a := by funext j; by_cases h : j=i <;> simp [h]
  right_inv a := by funext j; by_cases h : j=i <;> simp [h]

/-- Averaging both choices of a single original vertex coordinate reproduces the original
uniform law on the Boolean label vector. -/
theorem mean_two_boolean_updates {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → ℝ) (i : ι) :
    (𝔼 a : ι → Bool, (g (Function.update a i false)+g (Function.update a i true))/2) =
      𝔼 a : ι → Bool, g a := by
  have fixed (a : ι → Bool) : Function.update a i (a i) = a := by
    funext j
    by_cases h : j=i <;> simp [Function.update,h]
  have flipped (a : ι → Bool) : Function.update a i (!(a i)) = flipLabel i a := by
    funext j
    by_cases h : j=i <;> simp [Function.update,flipLabel,h]
  have pair (a : ι → Bool) :
      g (Function.update a i false)+g (Function.update a i true) = g a + g (flipLabel i a) := by
    have h := fixed a
    have h' := flipped a
    cases bit : a i with
    | false => rw [bit] at h h'; simpa only [Bool.not_false] using congrArg₂ (fun x y => g x + g y) h h'
    | true =>
      rw [bit] at h h'
      have both := congrArg₂ (fun x y => g x + g y) h h'
      simpa only [Bool.not_true,add_comm] using both
  have flipMean : (𝔼 a : ι → Bool, g (flipLabel i a)) = 𝔼 a : ι → Bool, g a :=
    Fintype.expect_equiv (flipLabel i) _ _ (fun _ => rfl)
  simp_rw [pair]
  rw [← Finset.expect_div,Finset.expect_add_distrib,flipMean]
  ring

private theorem reflect_partial_overwrite {X : Type*} {m : ℕ}
    (F : (Fin m → Bool) → (Fin m → X) → ℂ) (S : Finset (Fin m)) (i : Fin m)
    (fresh : i ∉ S) (a : Fin m → Bool) (b : Bool) :
    reflectAt (fun v => F (overwriteBoxLabels S a v)) i b =
      fun v => F (overwriteBoxLabels (insert i S) (Function.update a i b) v) := by
  classical
  funext v x
  apply congrArg (fun z => F z x)
  funext j
  by_cases ji : j=i
  · subst j
    simp [overwriteBoxLabels,fresh,reflectAt]
  · simp [overwriteBoxLabels,ji,reflectAt]

/-- The completely diagonal member is averaged over *all* original Boolean labels, with
its exact uniform weight. This is the finite arithmetic-mean form of Gowers–Cauchy–Schwarz. -/
theorem box_average_all_diagonals {X : Type*} [Fintype X] {k : ℕ}
    (F : (Fin (k+1) → Bool) → (Fin (k+1) → X) → ℂ) :
    (endpointBoxAverage F).re ≤
      𝔼 a : Fin (k+1) → Bool, (endpointBoxAverage (fun _ : Fin (k+1) → Bool => F a)).re := by
  classical
  have partial (S : Finset (Fin (k+1))) : (endpointBoxAverage F).re ≤
      𝔼 a : Fin (k+1) → Bool, (endpointBoxAverage (fun v => F (overwriteBoxLabels S a v))).re := by
    induction S using Finset.induction_on with
    | empty => simp [overwriteBoxLabels]
    | @insert i S fresh ih =>
      let g (a : Fin (k+1) → Bool) :=
        (endpointBoxAverage (fun v => F (overwriteBoxLabels (insert i S) a v))).re
      have one (a : Fin (k+1) → Bool) :
          (endpointBoxAverage (fun v => F (overwriteBoxLabels S a v))).re ≤
            (g (Function.update a i false) + g (Function.update a i true))/2 := by
        apply (Complex.re_le_norm _).trans
        have two := box_any_reflections (fun v => F (overwriteBoxLabels S a v)) i
        simpa only [reflect_partial_overwrite F S i fresh,g] using two
      have step := Finset.expect_le_expect (s := Finset.univ) (fun a _ => one a)
      rw [mean_two_boolean_updates] at step
      exact ih.trans step
  simpa [overwriteBoxLabels] using partial Finset.univ

end E138Regularity.Higher
