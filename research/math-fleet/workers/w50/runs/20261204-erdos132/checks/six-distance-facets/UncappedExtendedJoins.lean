import UncappedElevenClique
import UncappedPairBound

namespace Erdos132.UncappedEleven
open Erdos132.SixPinClique

theorem extended_base (i : Nat) (b : Bank) : (extended i b).base=b.base := by
  unfold extended
  split <;> rfl

theorem extended_stars (i : Nat) (b : Bank) : (extended i b).stars=b.stars := by
  unfold extended
  split <;> rfl

theorem extended_distances (i : Nat) (b : Bank) (p : State) :
    distances (extended i b) p=distances b p := by
  unfold distances
  rw [extended_base]

theorem extended_colour {i s t h : Nat} {b : Bank}
    (physical : h∈colors b s t ∨ Erdos132.UncappedPairBound.special i s t h=true) :
    h∈colors (extended i b) s t := by
  rcases physical with old|extra
  · rcases Decidable.em (i=4) with hi|hi
    · rw [extended,if_pos hi]
      obtain ⟨p,hp,eq⟩:=List.mem_map.mp old
      obtain ⟨orig,fit⟩:=List.mem_filter.mp hp
      exact List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨List.mem_cons_of_mem _ orig,fit⟩,eq⟩
    · simpa only [extended,if_neg hi] using old
  · have hit : i=4 ∧ s=2586 ∧ t=12882 ∧ h=0 := of_decide_eq_true extra
    obtain ⟨rfl,rfl,rfl,rfl⟩:=hit
    exact List.mem_map.mpr ⟨⟨2586,12882,0⟩,List.mem_filter.mpr ⟨List.mem_cons_self,by decide⟩,rfl⟩

end Erdos132.UncappedEleven
#print axioms Erdos132.UncappedEleven.extended_colour
