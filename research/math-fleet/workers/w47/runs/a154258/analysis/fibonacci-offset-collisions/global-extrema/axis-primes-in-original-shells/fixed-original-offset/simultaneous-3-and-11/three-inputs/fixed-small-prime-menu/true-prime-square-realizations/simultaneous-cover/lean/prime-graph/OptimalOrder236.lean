import ElementaryOrder
import OptimalOrder001
import OptimalOrder228
import OptimalOrder235

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_49318658416749586840919 : Nat.Prime 49318658416749586840919 := by
  apply prime_from_factor_list (F:=49318658416749586840918) (w:=11) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,43067,572580611799632977] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact prime_2
    · exact prime_43067
    · exact prime_572580611799632977
  · exact power_one (lowBits 78 49318658416749586840918) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 49318658416749586840919, ((11 : ZMod 49318658416749586840919)^(49318658416749586840918/2)-1)*v=1 :=
      unit_check 49318658416749586840919 11 (49318658416749586840918/2) 24659329208374793420459 (lowBits 78 (49318658416749586840918/2)) (by decide +kernel) (by decide +kernel)
    have check_43067 : ∃ v : ZMod 49318658416749586840919, ((11 : ZMod 49318658416749586840919)^(49318658416749586840918/43067)-1)*v=1 :=
      unit_check 49318658416749586840919 11 (49318658416749586840918/43067) 17661881867037983074221 (lowBits 78 (49318658416749586840918/43067)) (by decide +kernel) (by decide +kernel)
    have check_572580611799632977 : ∃ v : ZMod 49318658416749586840919, ((11 : ZMod 49318658416749586840919)^(49318658416749586840918/572580611799632977)-1)*v=1 :=
      unit_check 49318658416749586840919 11 (49318658416749586840918/572580611799632977) 45100913230715393924406 (lowBits 78 (49318658416749586840918/572580611799632977)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact check_2
    · exact check_43067
    · exact check_572580611799632977

#print axioms prime_49318658416749586840919
end A154258.OptimalPrimeGraph
