import BoundaryComposition
import SuffixCapacity

namespace Erdos142Interval90.SuffixSearch.ThresholdCapacity
open FourTermInterval FourTermInterval.Extrema FourTermInterval.GroupedMask FourTermInterval.AvailabilityCatalogue
open Erdos142Interval90.TruthColumns Erdos142Interval90.Boundary

/-- A single bit can certify an upper bound on every free selection contained
in the physical availability mask. Its truth table contains all free seeds of
size bound+1 and is closed under adjoining one available site. -/
theorem excluded {width bound word : Nat} (pages : Pages) (inside : word < 2^width)
    (closed : Closed pages.packed width)
    (seeds : validMasks width (bound+1) &&& pages.packed = validMasks width (bound+1))
    (absent : pages.lookup word = false) : Local width word bound := by
  intro s free sub
  apply Nat.le_of_not_lt
  intro large
  obtain ⟨t, counted, chosen⟩ := thin s 0 width (bound+1) (by omega)
  have legal : Free t width := by
    intro a d pos room p0 p1 p2 p3
    exact free a d pos room (chosen _ p0) (chosen _ p1) (chosen _ p2) (chosen _ p3)
  have entry := valid_member legal counted
  have contains := congrArg (fun plane : Nat => plane.testBit (mask t 0 width)) seeds
  simp only [Nat.testBit_and,entry,Bool.true_and] at contains
  have supported (i : Nat) (h : i < width) (on : t i = true) : word.testBit i = true :=
    sub i h (chosen i on)
  have reached := monotone closed t word.testBit supported contains
  rw [decode inside] at reached
  exact Bool.noConfusion (absent.symm.trans ((pages.lookup_correct word).trans reached))

/-- A finite decision tree selects certified upper bounds. Each false bit
permits the indicated bound on the entire availability mask. -/
inductive Tree where
  | leaf
  | branch (bound : Nat) (pages : Pages) (lower higher : Tree)

def Tree.lookup : Tree → Nat → Nat → Nat
  | .leaf, _, fallback => fallback
  | .branch bound pages lower higher, word, fallback =>
      if pages.lookup word then higher.lookup word fallback else lower.lookup word bound

def Tree.Certified (width : Nat) : Tree → Prop
  | .leaf => True
  | .branch bound pages lower higher =>
    (∀ word, word < 2^width → pages.lookup word = false → Local width word bound) ∧
    lower.Certified width ∧ higher.Certified width

theorem Tree.local_bound {width : Nat} (tree : Tree) (valid : tree.Certified width)
    (word : Nat) (inside : word < 2^width) (fallback : Nat) (initial : Local width word fallback) :
    Local width word (tree.lookup word fallback) := by
  induction tree generalizing fallback with
  | leaf => exact initial
  | branch bound pages lower higher ihLower ihHigher =>
    rcases valid with ⟨head, left, right⟩
    cases h : pages.lookup word with
    | false =>
      rw [Tree.lookup, h]
      exact ihLower left bound (head word inside h)
    | true =>
      rw [Tree.lookup, h]
      exact ihHigher right fallback initial

theorem oracle {width : Nat} (tree : Tree) (valid : tree.Certified width)
    (base : Nat → Nat) (initial : Oracle width base) : Oracle width (fun w => tree.lookup w (base w)) :=
  fun w inside => tree.local_bound valid w inside (base w) (initial w inside)

end Erdos142Interval90.SuffixSearch.ThresholdCapacity
