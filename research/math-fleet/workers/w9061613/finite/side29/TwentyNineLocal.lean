import InnerSectorSelection
import TwentyNineChecks0
import TwentyNineChecks1
import TwentyNineChecks2
import TwentyNineChecks3
namespace PentominoTwentyNine
open PentominoSeventeen

def fixed (side k : Nat) : Local.Shape :=
  ⟨if side<2 then 13 else 14,if side=0 ∨ side=3 then 13 else 14,k,by split <;> decide,by split <;> decide⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem geometry (s : Fin 4) (j : Fin 2) : Inner.Facts (fixed s.val (j.val+2)) := by
  fin_cases s <;> fin_cases j <;> constructor
  all_goals first | rfl | (constructor <;> decide +kernel) | decide +kernel

theorem record (s : Fin 4) (j : Fin 2) :
    let S := fixed s.val (j.val+2)
    Inner.verify S.a S.b S.count 90 (condition s.val S.count)=true := by
  fin_cases s <;> fin_cases j <;> first
  | exact checked_0_2
  | exact checked_0_3
  | exact checked_1_2
  | exact checked_1_3
  | exact checked_2_2
  | exact checked_2_3
  | exact checked_3_2
  | exact checked_3_3

theorem sector {side k full : Nat} (bound : side<4) (enough : 2≤k) (D : Local.Data (fixed side k) full)
    (inside : Inner.Designated D)
    (core : ∀ p<Local.area (fixed side k), p/((fixed side k).b+2)<(fixed side k).a →
      p%((fixed side k).b+2)<(fixed side k).b → full.testBit p=true) :
    condition side k (Box.horizontal (fixed side k).a (fixed side k).b full)
      (Box.vertical (fixed side k).a (fixed side k).b full)=true := by
  by_cases many : 4≤k
  · exact large_quota many
  · obtain ⟨j,hj,rfl⟩ : ∃ j<2, k=j+2 := ⟨k-2,by omega,by omega⟩
    exact Inner.physical_test (geometry ⟨side,bound⟩ ⟨j,hj⟩) D inside core
      (condition side (j+2)) (record ⟨side,bound⟩ ⟨j,hj⟩)

end PentominoTwentyNine
#print axioms PentominoTwentyNine.sector
