import Symmetry
import PhysicalBudget

namespace Packing33Pilot.Symmetry
open OMA.S_oeis_a214294 Budget

def transposeCounts (q : Counts) : Counts :=
  ⟨q.nw,q.west,q.sw,q.north,q.center,q.south,q.ne,q.east,q.se⟩

def reflectRowCounts (q : Counts) : Counts :=
  ⟨q.sw,q.south,q.se,q.west,q.center,q.east,q.nw,q.north,q.ne⟩

theorem counts_transpose {F : Family} (hF : IsPacking 33 F) :
    ofHoles (holes 33 (transform transpose F)) = transposeCounts (ofHoles (holes 33 F)) := by
  simp only [ofHoles,transposeCounts,Finset.filter_filter]
  simp only [filtered_holes_card transpose hF]
  simp only [transpose,transposePoint,and_comm]
  congr 1 <;> apply congrArg Finset.card <;> ext p <;>
    simp only [Finset.mem_filter] <;> tauto

theorem counts_reflectRow {F : Family} (hF : IsPacking 33 F) :
    ofHoles (holes 33 (transform reflectRow F)) = reflectRowCounts (ofHoles (holes 33 F)) := by
  have below (r : Nat) : 32-r < 16 ↔ 16 < r := by omega
  have middle (r : Nat) : 32-r = 16 ↔ r = 16 := by omega
  have above (r : Nat) : 16 < 32-r ↔ r < 16 := by omega
  simp only [ofHoles,reflectRowCounts,Finset.filter_filter]
  simp only [filtered_holes_card reflectRow hF]
  simp only [reflectRow,reflectRowPoint,below,middle,above]

/-- Any of the four physical caps can be made the upper cap by a sequence
of exact whole-board isometries, with both packing and hole cardinality preserved. -/
theorem normalize_cap {F : Family} (hF : IsPacking 33 F) (m : Nat)
    (attained : hasCap (ofHoles (holes 33 F)) m) :
    ∃ G : Family, IsPacking 33 G ∧ (holes 33 G).card = (holes 33 F).card ∧
      (ofHoles (holes 33 G)).nw + (ofHoles (holes 33 G)).north +
        (ofHoles (holes 33 G)).ne = m := by
  rcases attained with top | bottom | left | right
  · exact ⟨F,hF,rfl,top⟩
  · refine ⟨transform reflectRow F,transform_packing reflectRow hF,holes_card reflectRow hF,?_⟩
    simpa only [counts_reflectRow hF,reflectRowCounts] using bottom
  · refine ⟨transform transpose F,transform_packing transpose hF,holes_card transpose hF,?_⟩
    simpa only [counts_transpose hF,transposeCounts] using left
  · let T := transform transpose F
    have hT : IsPacking 33 T := transform_packing transpose hF
    refine ⟨transform reflectRow T,transform_packing reflectRow hT,
      (holes_card reflectRow hT).trans (holes_card transpose hF),?_⟩
    simpa only [counts_reflectRow hT,counts_transpose hF,reflectRowCounts,transposeCounts,T] using right

end Packing33Pilot.Symmetry
