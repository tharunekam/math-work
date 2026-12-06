import ThirteenOrbitGeometry
import ThirteenRepresentativeProfiles
import ExactCensusFrequency

namespace Erdos132.ThirteenOrbitDistribution

open Finset
open Erdos132.ThirteenCuts (Vertex)
open Erdos132.PackedTriangle (Edge)
open Erdos132.EqualityPattern (radius code)
open Erdos132.ThirteenWordOrbit (Covered representative)
open Erdos132.ExtensionCensus (Plane)
open OMA.S_erdos_132 (rareDistances)

set_option maxRecDepth 45000
set_option maxHeartbeats 16000000

def count (i : Fin 325) : ℕ := (#[3,4,4,3,5,4,3,4,4,4,4,4,3,4,4,4,4,4,3,4,4,4,4,4,3,4,4,4,4,3,4,4,4,4,3,4,5,4,4,3,4,4,4,4,4,4,4,3,4,3,4,3,3,4,4,3,4,3,3,3,3,3,3,4,4,4,3,4,4,4,3,4,4,3,4,4,4,3,4,3,4,3,3,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,3,4,3,5,3,3,3,3,5,4,5,5,4,5,5,5,4,4,4,5,3,4,4,4,3,3,3,3,4,4,3,4,3,4,4,3,3,4,4,3,3,4,4,3,3,4,5,3,4,5,5,4,5,4,5,5,5,5,4,4,4,3,4,3,3,5,3,3,4,4,3,3,4,4,4,4,4,4,4,4,4,4,5,5,5,5,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,7,6,3,3,4,4,3,4,4,3,4,3,3,3,4,4,4,4,4,4,4,4,4,3,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,5,5,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,5,5,4,5,4,4,4,4,4,4,5,5,4,4,4,4,4,3,4,3,5,5,5,5,4,4,4,4,5,4,4,5,4,4,4,5,5,5,5,4,4,4] : Array ℕ).getD i.val 0

private theorem table :
    (List.finRange 325).map (fun i => (representative i,count i)) =
      Erdos132.ThirteenRepresentativeProfiles.profiles := by decide

private def seven (w : ℕ) : Bool := (List.range 78).all (fun j => decide (((w >>> (3*j))%8) < 7))

private theorem seven_table : (List.finRange 325).all (fun i => seven (representative i))=true := by decide

private theorem bounded (i : Fin 325) (e : Edge) : code (representative i) e < 7 := by
  have checked := List.all_eq_true.mp seven_table i (List.mem_finRange i)
  let a := e.val.1.val
  let b := e.val.2.val
  let k := a*(25-a)/2+(b-a-1)
  have limit : ∀ p q : Vertex, p<q → p.val*(25-p.val)/2+(q.val-p.val-1)<78 := by decide
  have bound : k<78 := limit e.val.1 e.val.2 e.property
  exact of_decide_eq_true (List.all_eq_true.mp checked k (List.mem_range.mpr bound))

/-- The profile count of a representative is exactly its number of rare physical distances,
for every relabelling and every Euclidean realization of the equality pattern. -/
theorem exact_class_count (i : Fin 325) {word : ℕ} (σ : Equiv.Perm Vertex)
    (matched : Erdos132.ReindexedPattern.Matches (representative i) word σ)
    (f : Vertex ↪ Plane) (physical : ∀ e g : Edge, code word e=code word g ↔ radius f e=radius f g) :
    (rareDistances (univ.map f)).card = count i := by
  have eq := Erdos132.ExactCensusFrequency.exact_pattern (word := representative i) (k := 7)
    (σ.toEmbedding.trans f)
    (Erdos132.ReindexedPattern.reindexed (representative := representative i)
      (measured := word) σ matched f physical) (bounded i)
  let row (j : Fin 325) : ℕ × ℕ := (representative j,count j)
  have before : row i ∈ (List.finRange 325).map row :=
    List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
  have mem : row i ∈ Erdos132.ThirteenRepresentativeProfiles.profiles :=
    Eq.mp (congrArg (fun l : List (ℕ × ℕ) => row i ∈ l) table) before
  have profile := Erdos132.ThirteenRepresentativeProfiles.exact_profile (record := row i) mem
  have same := congrArg (fun s : Finset Plane => (rareDistances s).card)
    (Erdos132.ReindexedPattern.same_sites σ f)
  exact same.symm.trans (eq.trans profile)

theorem histogram : ([3,4,5,6,7].map fun r : ℕ =>
    ((List.finRange 325).filter fun i => count i == r).length)=[69,214,40,1,1] := by decide

end Erdos132.ThirteenOrbitDistribution
#print axioms Erdos132.ThirteenOrbitDistribution.exact_class_count
#print axioms Erdos132.ThirteenOrbitDistribution.histogram
