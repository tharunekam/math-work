import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Basic

namespace OrdinalRay

open Set Cardinal
open scoped Cardinal

/-- Reorder any injectively coded forest with parents of smaller natural
level. The maximum ancestral code keeps every initial segment smaller
than κ, including for singular κ. -/
theorem cardinal_forest_order_key {X K : Type} [LinearOrder K]
    {κ : Cardinal.{0}} (count : ∀ k : K, #(Set.Iic k) < κ) (code : X ↪ K)
    (parent : X → Option X) (level : X → ℕ) (lower : ∀ x p, parent x = some p → level p < level x) :
    ∃ key : X → (K ×ₗ ℕ) ×ₗ K, Function.Injective key ∧
      (∀ x p, parent x = some p → key p < key x) ∧
      ∀ x, #({y | key y < key x} : Set X) < κ := by
  classical
  let rel (x y : X) := level x < level y
  have wf : WellFounded rel := (measure level).wf
  let next (x : X) (prev : ∀ y, rel y x → K) : K :=
    match h : parent x with
    | none => code x
    | some p => max (code x) (prev p (lower x p h))
  let peak : X → K := wf.fix next
  have unfoldPeak (x : X) : peak x = next x (fun p _ => peak p) := WellFounded.fix_eq _ _ _
  have first (x : X) (h : parent x = none) : peak x = code x := by
    rw [unfoldPeak x]
    dsimp only [next]
    split
    · rfl
    · rename_i q hq
      simp [h] at hq
  have later (x p : X) (h : parent x = some p) : peak x = max (code x) (peak p) := by
    rw [unfoldPeak x]
    dsimp only [next]
    split
    · rename_i hn
      simp [h] at hn
    · rename_i q hq
      cases Option.some.inj (hq.symm.trans h)
      rfl
  have code_le (x : X) : code x ≤ peak x := by
    cases h : parent x with
    | none => exact (first x h).ge
    | some p => exact (le_max_left _ _).trans_eq (later x p h).symm
  let key (x : X) : (K ×ₗ ℕ) ×ₗ K := toLex (toLex (peak x, level x), code x)
  have firstLt (x y : X) (h : peak x < peak y) : key x < key y :=
    Prod.Lex.left _ _ (Prod.Lex.left _ _ h)
  refine ⟨key, ?_, ?_, ?_⟩
  · intro x y eq
    exact code.injective (congrArg (fun p : (K ×ₗ ℕ) ×ₗ K => (ofLex p).2) eq)
  · intro x p h
    have le : peak p ≤ peak x := (le_max_right _ _).trans_eq (later x p h).symm
    rcases le.lt_or_eq with lt | eq
    · exact firstLt p x lt
    · apply Prod.Lex.left
      change Prod.Lex (· < ·) (· < ·) (peak p, level p) (peak x, level x)
      rw [eq]
      exact Prod.Lex.right _ (lower x p h)
  · intro x
    apply (Cardinal.mk_le_mk_of_subset (t := code ⁻¹' Set.Iic (peak x)) ?_).trans_lt
      ((Cardinal.mk_preimage_of_injective code (Set.Iic (peak x)) code.injective).trans_lt (count (peak x)))
    intro y below
    exact (code_le y).trans (le_of_not_gt (fun greater => (firstLt x y greater).not_ge below.le))

end OrdinalRay

#print axioms OrdinalRay.cardinal_forest_order_key
