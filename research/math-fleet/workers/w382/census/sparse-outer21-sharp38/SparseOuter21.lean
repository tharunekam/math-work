import DenseRightSpectrum
import Fibre21Scores
import SparseCentralCatalogue

namespace Erdos142Interval90.SparseOuter21
open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.DenseRightSpectrum

/-- Reject every continuation containing exactly eighteen points on the right. -/
def certificate (word : Nat) : Bool :=
  rightCensus Fibre21.Checked.backScore Fibre21.Checked.Back.rows word 18 []

def Checked (words : List Nat) : Prop := ∀ w ∈ words, certificate w = true

theorem of_all {words : List Nat} (h : words.all certificate = true) : Checked words :=
  fun w hw => List.all_eq_true.mp h w hw

theorem append {xs ys : List Nat} (hx : Checked xs) (hy : Checked ys) : Checked (xs ++ ys) := by
  intro w member
  rcases List.mem_append.mp member with left | right
  · exact hx w left
  · exact hy w right

theorem right_of_catalogue (checked : Checked SparseCentral.Original.originalWords)
    {s : Nat → Bool} (free : Free s 90) (left : count s 0 45 = 21)
    (few : count s 0 12 ≤ 3) : count s 45 45 ≤ 17 := by
  have first : Free s 45 := by
    intro a d pos inside h₀ h₁ h₂ h₃
    exact free a d pos (by omega) h₀ h₁ h₂ h₃
  have mem := SparseCentral.Original.all_halves first left few
  exact at_most free (mask s 0 45) 17 rfl Fibre21.Checked.back_valid
    Fibre21.Checked.Back.rows (checked _ mem)

def witness : Nat := 286654987325894456583614478

theorem attained : ∃ s : Nat → Bool, Free s 90 ∧ count s 0 45 = 21 ∧
    count s 0 12 ≤ 3 ∧ count s 0 90 = 38 := by
  refine ⟨witness.testBit, PackedFree.sound 90 witness (by decide +kernel), ?_, ?_, ?_⟩ <;>
    decide +kernel

end Erdos142Interval90.SparseOuter21
