import CornerSavedBlockerDataReview

/-! Row-major dense exact-hole clauses, independent of incidence and counter models. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

open Std.Sat
open Packing35.CornerBlockerReview
namespace Packing35.CornerSavedBlockerReview

def regionPositions : List Cell :=
  (List.range 289).map (fun n => (n/17,n%17))

theorem regionPositions_mem (p : Cell) :
    p ∈ regionPositions ↔ p ∈ region := by
  have bounds (q : Cell) : q ∈ region ↔ q.1 < 17 ∧ q.2 < 17 := by
    rcases q with ⟨r,c⟩
    simp [region,PhysicalSymmetryReview.corner,board] <;> omega
  simp only [regionPositions,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨n,hn,rfl⟩
    apply (bounds _).mpr
    dsimp
    constructor <;> omega
  · intro inside
    have limits := (bounds p).mp inside
    refine ⟨17*p.1+p.2,by omega,?_⟩
    apply Prod.ext <;> dsimp <;> omega

def denseExactClause (S : Tile) : CNF.Clause Nat :=
  ((regionPositions.filter (fun p => decide (p ∈ S))).map
      (fun p => (holeCode p,false))) ++
    ((regionPositions.filter (fun p => decide (p ∉ S))).map
      (fun p => (holeCode p,true)))

theorem denseExactClause_set (S : Tile) (inside : S ⊆ region) :
    (denseExactClause S).toFinset =
      S.image (fun p => (holeCode p,false)) ∪
        (region \ S).image (fun p => (holeCode p,true)) := by
  ext lit
  simp only [List.mem_toFinset,denseExactClause,List.mem_append,List.mem_map,
    List.mem_filter,decide_eq_true_iff,regionPositions_mem,Finset.mem_union,
    Finset.mem_image,Finset.mem_sdiff]
  constructor
  · rintro (⟨p,⟨hr,hs⟩,same⟩ | ⟨p,⟨hr,hs⟩,same⟩)
    · exact Or.inl ⟨p,hs,same⟩
    · exact Or.inr ⟨p,⟨hr,hs⟩,same⟩
  · rintro (⟨p,hs,same⟩ | ⟨p,⟨hr,hs⟩,same⟩)
    · exact Or.inl ⟨p,⟨inside hs,hs⟩,same⟩
    · exact Or.inr ⟨p,⟨hr,hs⟩,same⟩

theorem doublePattern_inside : ∀ i : Fin 4, doublePattern i ⊆ region := by
  decide +kernel

#print axioms regionPositions_mem
#print axioms denseExactClause_set
#print axioms doublePattern_inside
end Packing35.CornerSavedBlockerReview
