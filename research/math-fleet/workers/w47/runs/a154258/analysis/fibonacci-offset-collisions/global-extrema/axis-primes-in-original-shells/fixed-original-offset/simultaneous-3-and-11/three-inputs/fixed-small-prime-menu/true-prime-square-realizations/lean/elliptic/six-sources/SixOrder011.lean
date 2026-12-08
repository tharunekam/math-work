import ElementaryOrder
import SixOrder001
import SixOrder004
import SixOrder005
import SixOrder006
import SixOrder007
import SixOrder010

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.SixPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_3149085910831754128579 : Nat.Prime 3149085910831754128579 := by
  apply prime_from_factor_list (F:=3149085910831754128578) (w:=7) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,3,3,7,5039,33353,148708126409] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_5039
    · exact prime_33353
    · exact prime_148708126409
  · exact power_one (lowBits 74 3149085910831754128578) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 3149085910831754128579, ((7 : ZMod 3149085910831754128579)^(3149085910831754128578/2)-1)*v=1 :=
      unit_check 3149085910831754128579 7 (3149085910831754128578/2) 1574542955415877064289 (lowBits 74 (3149085910831754128578/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 3149085910831754128579, ((7 : ZMod 3149085910831754128579)^(3149085910831754128578/3)-1)*v=1 :=
      unit_check 3149085910831754128579 7 (3149085910831754128578/3) 1444553540276870827021 (lowBits 74 (3149085910831754128578/3)) (by decide +kernel) (by decide +kernel)
    have check_7 : ∃ v : ZMod 3149085910831754128579, ((7 : ZMod 3149085910831754128579)^(3149085910831754128578/7)-1)*v=1 :=
      unit_check 3149085910831754128579 7 (3149085910831754128578/7) 1154112349065886502975 (lowBits 74 (3149085910831754128578/7)) (by decide +kernel) (by decide +kernel)
    have check_5039 : ∃ v : ZMod 3149085910831754128579, ((7 : ZMod 3149085910831754128579)^(3149085910831754128578/5039)-1)*v=1 :=
      unit_check 3149085910831754128579 7 (3149085910831754128578/5039) 2697310329916064686968 (lowBits 74 (3149085910831754128578/5039)) (by decide +kernel) (by decide +kernel)
    have check_33353 : ∃ v : ZMod 3149085910831754128579, ((7 : ZMod 3149085910831754128579)^(3149085910831754128578/33353)-1)*v=1 :=
      unit_check 3149085910831754128579 7 (3149085910831754128578/33353) 435927926492313167277 (lowBits 74 (3149085910831754128578/33353)) (by decide +kernel) (by decide +kernel)
    have check_148708126409 : ∃ v : ZMod 3149085910831754128579, ((7 : ZMod 3149085910831754128579)^(3149085910831754128578/148708126409)-1)*v=1 :=
      unit_check 3149085910831754128579 7 (3149085910831754128578/148708126409) 544789898415117820854 (lowBits 74 (3149085910831754128578/148708126409)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_3
    · exact check_3
    · exact check_7
    · exact check_5039
    · exact check_33353
    · exact check_148708126409

#print axioms prime_3149085910831754128579
end A154258.SixPrimeGraph
