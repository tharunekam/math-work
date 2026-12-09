import CoreFourGenericPairCover
import IndexedPalette

namespace Erdos132.CoreFourUnorderedPairs

open Erdos132.PlanarGram Erdos132.PatternRestriction Erdos132.ReflectedPattern
open Erdos132.CoreFourGenericPairCover

set_option maxHeartbeats 0
set_option maxRecDepth 150000

def swapObservers : Fin 8 ↪ Fin 8 where
  toFun := ![0, 1, 2, 3, 4, 5, 7, 6]
  inj' := by decide +kernel

private theorem swapped_edges : ∀ a b : Fin 6, ∀ rank : Fin 7, ∀ i j : Fin 8, i ≠ j →
    label (colour (k := 7) (pairWord a b rank)) (swapObservers i) (swapObservers j) =
      label (colour (k := 7) (pairWord b a rank)) i j := by decide +kernel

def embedding (a b : Fin 6) (rank : Fin 7) :
    Embedding (colour (n := 8) (k := 7) (pairWord b a rank))
      (colour (n := 8) (k := 7) (pairWord a b rank)) where
  site := swapObservers
  colour := Function.Embedding.refl _
  edges := swapped_edges a b rank

private instance (word : Nat) : Decidable (AllSevenColors word) := by
  unfold AllSevenColors
  infer_instance

private theorem swap_full : ∀ a b : Fin 6, ∀ rank : Fin 7,
    AllSevenColors (pairWord a b rank) → AllSevenColors (pairWord b a rank) := by
  decide +kernel

theorem excludes_word (a b : Fin 6) (rank : Fin 7)
    (full : AllSevenColors (pairWord a b rank)) : ¬ Actual (pairWord a b rank) := by
  intro actual
  rcases le_total b a with ordered | ordered
  · exact excludes_pair a b rank ordered full actual
  · exact excludes_pair b a rank ordered (swap_full a b rank full)
      (restrict_realization (embedding a b rank) actual)

open scoped Classical

/-- Every ordered choice of the two physical observers satisfies the same pair obstruction. -/
theorem excludes_measured (a b : Fin 6) (rank : Fin 7)
    (p : Fin 8 → Plane) (injective : Function.Injective p)
    (x : Fin 7 → ℝ) (distinct : Function.Injective x)
    (measured : ∀ i j, i < j → sqDist (p i) (p j) = x (joinedLabel a b rank i j))
    (large : ∀ omitted : Fin 8,
      7 ≤ (((Finset.univ.erase omitted).image p).offDiag.image
        (fun pair => dist pair.1 pair.2)).card) : False := by
  have edges : ∀ i j, i < j → sqDist (p i) (p j) = x (colour (k := 7) (pairWord a b rank) i j) := by
    intro i j ordered
    simpa only [word_agrees a b rank i j ordered] using measured i j ordered
  have full : AllSevenColors (pairWord a b rank) :=
    Erdos132.IndexedPalette.after_deletion p x _ edges large
  exact excludes_word a b rank full ⟨p, x, injective, distinct, edges⟩

end Erdos132.CoreFourUnorderedPairs

#print axioms Erdos132.CoreFourUnorderedPairs.embedding
#print axioms Erdos132.CoreFourUnorderedPairs.excludes_word
#print axioms Erdos132.CoreFourUnorderedPairs.excludes_measured
