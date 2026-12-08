import LocalPruningPersistence
import AdaptivePathGameCore

/-! Winning starts in ordered copies of a missing independent type. -/

namespace OrdinalRay

open Ordinal Cardinal Set SimpleGraph
open scoped Cardinal

/-- In every ordered copy of a missing principal type, the winning starts
for every finite game themselves have the full order type of the copy. -/
theorem missing_type_forces_adaptive_paths {V : Type} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (rayless : ¬ HasRay G) (η : Ordinal)
    {κ : Cardinal} (reg : κ.IsRegular) (eligible : κ ≤ (ω ^ η).card)
    (absent : ω ^ η ∉ independentSpectrum G)
    (e : (fun x y : (ω ^ η).ToType => x < y) ↪r (fun x y : V => x < y))
    (n : ℕ) :
    typeLT {v | DegreePruning.wins κ (G.comap e).neighborSet n v} = ω ^ η := by
  have same : {v | DegreePruning.wins κ (G.comap e).neighborSet n v} =
      DegreePruning.layer κ (G.comap e).neighborSet Set.univ (n : Ordinal) :=
    Set.ext (DegreePruning.wins_iff_layer κ (G.comap e).neighborSet n)
  rw [same]
  exact missing_principal_persists_on_every_copy G rayless η reg eligible absent e n

/-- A full-order-type set of roots works simultaneously for every obstacle
of size less than κ. Each root outside the obstacle starts a simple path of
the prescribed length entirely within the ordered copy. -/
theorem full_type_of_robust_simple_path_starts {V : Type} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (rayless : ¬ HasRay G) (η : Ordinal)
    {κ : Cardinal} (reg : κ.IsRegular) (eligible : κ ≤ (ω ^ η).card)
    (absent : ω ^ η ∉ independentSpectrum G)
    (e : (fun x y : (ω ^ η).ToType => x < y) ↪r (fun x y : V => x < y))
    (n : ℕ) :
    ∃ S : Set (ω ^ η).ToType, typeLT S = ω ^ η ∧
      ∀ v ∈ S, ∀ B : Set (ω ^ η).ToType, #B < κ → v ∉ B →
        ∃ t : List (ω ^ η).ToType, t.length = n ∧ (v :: t).Nodup ∧
          List.IsChain (fun x y => y ∈ (G.comap e).neighborSet x) (v :: t) ∧
          ∀ w ∈ v :: t, w ∉ B := by
  refine ⟨{v | DegreePruning.wins κ (G.comap e).neighborSet n v},
    missing_type_forces_adaptive_paths G rayless η reg eligible absent e n,?_⟩
  exact fun v win => DegreePruning.simple_path_avoiding reg.aleph0_le
    (G.comap e).neighborSet n v win

end OrdinalRay

#print axioms DegreePruning.large_iff_escapes
#print axioms DegreePruning.wins_iff_layer
#print axioms DegreePruning.simple_path_avoiding
#print axioms OrdinalRay.missing_type_forces_adaptive_paths
#print axioms OrdinalRay.full_type_of_robust_simple_path_starts
