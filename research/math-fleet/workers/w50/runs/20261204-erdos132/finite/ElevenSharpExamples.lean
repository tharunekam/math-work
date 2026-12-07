import TriangularRareExamples

namespace Erdos132.ElevenSharpExamples

open Finset Erdos132.PlanarGram Erdos132.TriangularModels Erdos132.TriangularRareExamples
open OMA.S_erdos_132 (rareDistances pairMultiplicity)
open scoped Classical

def omitted : Fin 3 → Point := ![(1,0),(2,0),(1,1)]

private theorem after_deleting : ∀ m, (triangular.erase (omitted m)).length=11 := by decide

def model (m : Fin 3) (i : Fin 11) : Point :=
  (triangular.erase (omitted m))[i.val]'(by rw [after_deleting m]; exact i.isLt)

def code : Fin 5 → ℤ := ![1,3,4,7,9]
def frequencies : Fin 3 → Fin 5 → ℕ := ![![21,13,10,9,2],![20,12,10,10,3],![18,12,10,12,3]]
def rareSize : Fin 3 → ℕ := ![3,3,2]

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem separated : ∀ m i j, i≠j → distSq (model m i) (model m j)≠0 := by decide
private theorem code_nonneg : ∀ r, 0≤code r := by decide
private theorem code_unique : ∀ i j, code i=code j → i=j := by decide
private theorem listed : ∀ m i j, i≠j → ∃ c, distSq (model m i) (model m j)=code c := by decide
private theorem occurs : ∀ m c, ∃ i j, i≠j ∧ distSq (model m i) (model m j)=code c := by decide
private theorem counts : ∀ m r, count (model m) (code r)=frequencies m r := by decide
private theorem light : ∀ m, (lightSet (model m) code).card=rareSize m := by decide

/-- Exact physical unordered-pair multiplicities of all three triangular eleven-site models. -/
theorem histogram (m : Fin 3) (r : Fin 5) :
    pairMultiplicity (sites (model m)) (radius (code r))=frequencies m r :=
  (multiplicity _ (separated m) _ (code_nonneg r)).trans (counts m r)

theorem cardinalities (m : Fin 3) :
    (sites (model m)).card=11 ∧ (rareDistances (sites (model m))).card=rareSize m := by
  refine ⟨size _ (separated m),?_⟩
  rw [rare_card _ code (separated m) code_nonneg (fun {_ _} h => code_unique _ _ h)
    (listed m) (occurs m)]
  exact light m

/-- The universal two-rare lower bound is attained at eleven sites. -/
theorem witness : ∃ A : Finset Plane, A.card=11 ∧ (rareDistances A).card=2 :=
  ⟨sites (model 2), (cardinalities 2).1, (cardinalities 2).2⟩

end Erdos132.ElevenSharpExamples
#print axioms Erdos132.ElevenSharpExamples.histogram
#print axioms Erdos132.ElevenSharpExamples.cardinalities
#print axioms Erdos132.ElevenSharpExamples.witness
