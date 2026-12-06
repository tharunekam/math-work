import W390SevenPattern
import W390QuartetHitting
import W390CleanFacts
import W390SplitLink

/-! Twelve explicit hosts for the lower bound on the number of nonpivot quartet tests. -/

namespace W390QuartetTests

open W390SevenPattern W390QuartetHitting
open W390SplitLink (Legal)

abbrev Host := Finset (Finset (Fin 8))
abbrev Tests := Finset (Finset (Fin 7))

/-- Label zero is the pivot. Nonpivot label i occupies host vertex i+1. -/
def liftSet (S : Finset (Fin 7)) : Finset (Fin 8) := S.image Fin.succ

/-- The host is uniform, realizes the exact pivot graph and passes every test
on a quartet that contains the pivot. -/
def FitsPivot (G : Host) : Prop :=
  G ⊆ (Finset.univ : Finset (Fin 8)).powersetCard 3 ∧
  (∀ i j : Fin 7, ({0,i.succ,j.succ} : Finset (Fin 8)) ∈ G ↔
    ({i,j} : Finset (Fin 7)) ∈ patternEdges) ∧
  ∀ Q ∈ (Finset.univ : Finset (Fin 8)).powersetCard 4, 0 ∈ Q →
    Legal ((G.hypergraphInduce Q).card)

/-- Each nontrivial quartet condition left after fixing the pivot faces. -/
def quartet : Fin 15 → Finset (Fin 7) :=
  ![{0,1,2,4}, {0,1,2,5}, {0,1,2,6}, {0,1,3,4}, {0,1,3,5},
    {0,1,3,6}, {0,1,4,5}, {0,2,3,4}, {0,2,3,6}, {0,2,4,6},
    {0,3,4,6}, {1,2,3,5}, {1,2,3,6}, {1,2,5,6}, {1,3,5,6}]

private theorem quartet_injective : Function.Injective quartet := by
  unfold Function.Injective
  decide +kernel

private def fixedOnes : Finset (Finset (Fin 7)) :=
  {{1,2,4}, {1,3,4}, {2,3,4}, {0,2,5}, {0,3,5}, {2,3,5}, {0,4,5}, {1,4,5},
   {0,1,6}, {0,4,6}, {2,4,6}, {3,4,6}, {1,5,6}, {2,5,6}, {3,5,6}}

private def freeFace : Fin 10 → Finset (Fin 7) :=
  ![{0,1,4}, {0,2,4}, {0,3,4}, {0,1,5}, {1,2,5},
    {1,3,5}, {0,2,6}, {1,2,6}, {0,3,6}, {1,3,6}]

private def freeMask : Fin 12 → ℕ := ![369,371,373,654,670,686,30,307,117,542,174,427]

/-- Add the crossing triples incident to the pivot to the fixed and free
nonpivot triples of this witness. -/
def witness (w : Fin 12) : Host :=
  let picked := (Finset.univ.filter (fun i : Fin 10 => (freeMask w).testBit i.val)).image freeFace
  (patternEdges.image (fun E => insert 0 (liftSet E))) ∪ ((fixedOnes ∪ picked).image liftSet)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem fits (w : Fin 12) : FitsPivot (witness w) := by
  unfold FitsPivot Legal
  fin_cases w <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
/-- The entire violation set on the 35 nonpivot quartets, including quartets
outside the fifteen-condition system. -/
theorem fails_exactly (w : Fin 12) :
    ∀ Q ∈ (Finset.univ : Finset (Fin 7)).powersetCard 4,
      ¬ Legal (((witness w).hypergraphInduce (liftSet Q)).card) ↔
        Q ∈ (badIndices w).image quartet := by
  unfold Legal
  fin_cases w <;> decide +kernel

/-- Any eight or fewer chosen nonpivot quartet tests have a common
three-uniform host with the declared pivot link. -/
theorem eight_quartets_are_compatible (T : Tests)
    (quartets : T ⊆ (Finset.univ : Finset (Fin 7)).powersetCard 4) (size : T.card ≤ 8) :
    ∃ G : Host, FitsPivot G ∧ ∀ Q ∈ T, Legal ((G.hypergraphInduce (liftSet Q)).card) := by
  classical
  let sel : Finset (Fin 15) := Finset.univ.filter (fun i => quartet i ∈ T)
  have bound : sel.card ≤ T.card := by
    calc
      sel.card = (sel.image quartet).card := (Finset.card_image_of_injective sel quartet_injective).symm
      _ ≤ T.card := Finset.card_le_card (by
        intro Q hQ
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hQ
        exact (Finset.mem_filter.mp hi).2)
  obtain ⟨w, miss⟩ : ∃ w : Fin 12, ¬ ∃ i ∈ badIndices w, i ∈ sel := by
    by_contra denied
    have hit : ∀ w : Fin 12, ∃ i ∈ badIndices w, i ∈ sel :=
      fun w => Classical.byContradiction (fun h => denied ⟨w,h⟩)
    have nine := lower sel hit
    omega
  refine ⟨witness w, fits w, ?_⟩
  intro Q hQ
  by_contra fails
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ((fails_exactly w Q (quartets hQ)).mp fails)
  exact miss ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ⟩⟩

end W390QuartetTests
