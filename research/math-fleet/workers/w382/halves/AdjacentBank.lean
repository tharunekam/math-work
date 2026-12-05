import AdjacentBase
import Verified18
import Certified24

namespace Erdos142Interval90.AdjacentHalves
open FourTermInterval FourTermInterval.AffineCover

theorem bounds_sound : BankSound bounds := by
  intro width cap member s free
  simp only [bounds,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at member
  rcases member with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact upper_of_search (by decide +kernel) free
  · exact upper12 free
  · exact upper18 free
  · exact Certified24.upper24 free

#print axioms bounds_sound
end Erdos142Interval90.AdjacentHalves
