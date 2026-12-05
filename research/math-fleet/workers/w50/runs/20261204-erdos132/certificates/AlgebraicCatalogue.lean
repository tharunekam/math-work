import EarlyCoverage
import ReducedExcluded
import PatternRestriction

namespace Erdos132.Coverage.AlgebraicCatalogue

open Erdos132.PlanarGram Erdos132.PatternRestriction Erdos132.Coverage.Catalogue
open Erdos132.Coverage.Early

/-- A determinant obstruction generated with its minimal palette rules out
the four-colour packed pattern as soon as every displayed edge agrees. -/
theorem of_table {n k : Nat} (small : k ≤ 4) (code : Nat) (table : Fin n → Fin n → Fin k)
    (agrees : ∀ i j, i < j → Fin.castLE small (table i j) = packed n code i j)
    (impossible : ∀ (p : Fin n → Plane), Function.Injective p → ∀ x : Fin k → ℝ,
      Function.Injective x → (∀ i j, i < j → sqDist (p i) (p j) = x (table i j)) → False) :
    ¬ Realizable (packed n code) := by
  rintro ⟨p, x, pinj, xinj, edge⟩
  have cast_inj : Function.Injective (Fin.castLE small) := by
    intro a b h
    exact Fin.ext (congrArg (fun z : Fin 4 => z.val) h)
  apply impossible p pinj (x ∘ Fin.castLE small) (xinj.comp cast_inj)
  intro i j ij
  simpa only [Function.comp_apply, agrees i j ij] using edge i j ij

def handled (i : Nat) : Prop :=
  ReducedExcluded.excluded (numbered i) = true →
    ¬ Realizable (packed (sites (numbered i)) (codes (numbered i)))

theorem skipped {first last : Nat}
    (h : Between (fun i => ReducedExcluded.excluded (numbered i) = false) first last) :
    Between handled first last := by
  intro i lo hi marked
  have no := h i lo hi
  rw [no] at marked
  contradiction

end Erdos132.Coverage.AlgebraicCatalogue

#print axioms Erdos132.Coverage.AlgebraicCatalogue.of_table
#print axioms Erdos132.Coverage.AlgebraicCatalogue.skipped
