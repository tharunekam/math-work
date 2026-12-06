import ThirteenSimilarityClasses
import ThirteenCensusRealized

namespace Erdos132.ThirteenGeometricCatalogue

open Erdos132.ThirteenCuts (Vertex)
open Erdos132.ExtensionCensus (Plane)
open Erdos132.PackedTriangle (Edge)
open Erdos132.EqualityPattern (code radius)
open Erdos132.ThirteenWordOrbit (representative)
open Erdos132.ThirteenOrbitRealization (HasModel)
open Erdos132.ThirteenUnlabelledRigidity (sites SimilarSets)
open Erdos132.ThirteenFingerprint (fingerprint recover)

def Pattern (w : ℕ) (f : Vertex ↪ Plane) : Prop :=
  ∀ e h : Edge, code w e=code w h ↔ radius f e=radius f h

theorem all_models (i : Fin 325) : HasModel (representative i) := by
  by_cases a : i=151
  · subst i
    exact Erdos132.ThirteenRegularRealization.regular151
  by_cases b : i=213
  · subst i
    exact Erdos132.ThirteenRegularRealization.regular213
  by_cases c : i=214
  · subst i
    exact Erdos132.ThirteenRegularRealization.regular214
  obtain ⟨m,valid,eq,_⟩ := Erdos132.TriangularRepresentativeIndex.model i a b c
  exact eq ▸ Erdos132.TriangularWordPhysicalModel.physical m valid

/-- A labelled realization for each of 325 pairwise non-similar actual plane
sets. Every realization of any of the 10,099 listed words is similar to
exactly one of them, whose integer graph invariant also recovers the index. -/
theorem catalogue :
    ∃ models : Fin 325 → (Vertex ↪ Plane),
      (∀ i, Pattern (representative i) (models i)) ∧
      (∀ i j, i=j ↔ SimilarSets (sites (models i)) (sites (models j))) ∧
      ∀ w : ℕ, (∃ b ∈ Erdos132.WordFrequency.census, ∃ p ∈ b, w ∈ p) →
        ∀ f : Vertex ↪ Plane, Pattern w f →
          ∃! i : Fin 325, SimilarSets (sites f) (sites (models i)) := by
  classical
  choose models patterns using all_models
  refine ⟨models,patterns,fun i j => Erdos132.ThirteenSimilarityClasses.named_iff i j
    (models i) (models j) (patterns i) (patterns j),?_⟩
  intro w listed f pattern
  obtain ⟨i,c,checked⟩ := Erdos132.ThirteenWordOrbit.complete listed
  let σ := Erdos132.ThirteenWordOrbit.permutation checked
  have original := Erdos132.ThirteenWordOrbit.matches checked
  have here := Erdos132.ThirteenUnlabelledRigidity.named i (σ.toEmbedding.trans f) (models i)
    (Erdos132.ReindexedPattern.reindexed σ original f pattern) (patterns i)
  refine ⟨i,by simpa only [Erdos132.ThirteenUnlabelledRigidity.reindexed_sites] using here,?_⟩
  intro j other
  obtain ⟨τ,otherWord⟩ := Erdos132.ThirteenSimilarityClasses.matches_of_similar f (models j)
    pattern (patterns j) other
  have eq := Erdos132.ThirteenFingerprint.invariant
    (Erdos132.ThirteenOrbitIdentification.preserves otherWord)
  have restored : recover (fingerprint w) = some j :=
    (congrArg recover eq).trans (Erdos132.ThirteenFingerprint.recovered j)
  exact Option.some.inj (restored.symm.trans (Erdos132.ThirteenOrbitIdentification.recover_of_matches original))

end Erdos132.ThirteenGeometricCatalogue
#print axioms Erdos132.ThirteenGeometricCatalogue.all_models
#print axioms Erdos132.ThirteenGeometricCatalogue.catalogue
