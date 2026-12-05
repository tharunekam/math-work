import ChordPhaseCoverage
import RegularRootCovers

namespace Erdos132.PhysicalChordSpectra

open Finset
open Erdos132.RegularChordOrder (angle phase)
open Erdos132.RegularRingCross (Model)
open Erdos132.RegularRingCoordinates (rootValue)
open Erdos132.RingCrossCount (Pair)
open scoped Classical

theorem internal_real_parts (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    internalRealParts n = ((range n).erase 0).image (fun k => Real.cos (angle n 0 k)) := by
  apply internal_real_parts_of_cover n hn
  exact Erdos132.RegularRootParameters.root_value_range (n := n) (by omega)

/-- When the inner order divides the outer order, every exceptional phase
has exactly one of the two aligned cosine spectra. The returned parity
is shared by all pairs in the configuration. -/
theorem exceptional_cross_real_parts (n m : ℕ) [NeZero n] [NeZero m] (hmn : m ∣ n)
    (t : ℂ) (exceptional : t^(2*n) = 1) :
    ∃ p : ℕ, p ≤ 1 ∧ crossRealParts n m t =
      (range n).image (fun k => Real.cos (angle n p k)) := by
  have same : (fun q : Pair n m => Erdos132.RingCrossCount.direction t q) =
      (fun q : Pair n m => t*Erdos132.RegularRootParameters.quotientValue q) := by
    funext q
    simp [Erdos132.RingCrossCount.direction,Erdos132.RingCrossCount.angle,
      Erdos132.RegularRootParameters.quotientValue,Erdos132.RegularRootParameters.rootValue]
  have use_cover (p : ℕ) (hp : p ≤ 1)
      (e : Set.range (fun q : Pair n m => t*Erdos132.RegularRootParameters.quotientValue q) =
        Set.range (Erdos132.RegularRootParameters.direction n p)) :
      ∃ p : ℕ, p ≤ 1 ∧ crossRealParts n m t =
        (range n).image (fun k => Real.cos (angle n p k)) := by
    refine ⟨p,hp,cross_real_parts_of_cover n m p t ?_⟩
    rw [same]
    exact e
  rcases Erdos132.RegularRootParameters.quotient_coset_or (n := n) (m := m)
    (Nat.pos_of_ne_zero (NeZero.ne n)) hmn t exceptional with e | e
  · exact use_cover 0 (by decide) e
  · exact use_cover 1 (by decide) e

theorem model_cross_real_parts (P : Model) (n m : ℕ) [NeZero n] [NeZero m] (hmn : m ∣ n)
    (exceptional : P.phase^(2*n) = 1) :
    ∃ p : ℕ, p ≤ 1 ∧ crossRealParts n m P.phase =
      (range n).image (fun k => Real.cos (angle n p k)) :=
  exceptional_cross_real_parts n m hmn P.phase exceptional

end Erdos132.PhysicalChordSpectra

#print axioms Erdos132.PhysicalChordSpectra.internal_real_parts
#print axioms Erdos132.PhysicalChordSpectra.exceptional_cross_real_parts
#print axioms Erdos132.PhysicalChordSpectra.model_cross_real_parts
