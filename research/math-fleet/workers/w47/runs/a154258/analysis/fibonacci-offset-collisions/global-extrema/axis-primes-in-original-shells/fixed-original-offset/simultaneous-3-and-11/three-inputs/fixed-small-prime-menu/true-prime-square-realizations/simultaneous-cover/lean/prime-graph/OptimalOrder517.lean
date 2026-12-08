import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder003
import OptimalOrder111
import OptimalOrder120
import OptimalOrder516

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_100696813871559648604951 : Nat.Prime 100696813871559648604951 := by
  apply prime_from_factor_list (F:=100696813871559648604950) (w:=6) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,3,5,5,11,43,1419264466124871721] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_11
    · exact prime_43
    · exact prime_1419264466124871721
  · exact power_one (lowBits 79 100696813871559648604950) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 100696813871559648604951, ((6 : ZMod 100696813871559648604951)^(100696813871559648604950/2)-1)*v=1 :=
      unit_check 100696813871559648604951 6 (100696813871559648604950/2) 50348406935779824302475 (lowBits 79 (100696813871559648604950/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 100696813871559648604951, ((6 : ZMod 100696813871559648604951)^(100696813871559648604950/3)-1)*v=1 :=
      unit_check 100696813871559648604951 6 (100696813871559648604950/3) 12673058473080163984490 (lowBits 79 (100696813871559648604950/3)) (by decide +kernel) (by decide +kernel)
    have check_5 : ∃ v : ZMod 100696813871559648604951, ((6 : ZMod 100696813871559648604951)^(100696813871559648604950/5)-1)*v=1 :=
      unit_check 100696813871559648604951 6 (100696813871559648604950/5) 36829578061009071995781 (lowBits 79 (100696813871559648604950/5)) (by decide +kernel) (by decide +kernel)
    have check_11 : ∃ v : ZMod 100696813871559648604951, ((6 : ZMod 100696813871559648604951)^(100696813871559648604950/11)-1)*v=1 :=
      unit_check 100696813871559648604951 6 (100696813871559648604950/11) 15685086373939006982684 (lowBits 79 (100696813871559648604950/11)) (by decide +kernel) (by decide +kernel)
    have check_43 : ∃ v : ZMod 100696813871559648604951, ((6 : ZMod 100696813871559648604951)^(100696813871559648604950/43)-1)*v=1 :=
      unit_check 100696813871559648604951 6 (100696813871559648604950/43) 63692759908763221890972 (lowBits 79 (100696813871559648604950/43)) (by decide +kernel) (by decide +kernel)
    have check_1419264466124871721 : ∃ v : ZMod 100696813871559648604951, ((6 : ZMod 100696813871559648604951)^(100696813871559648604950/1419264466124871721)-1)*v=1 :=
      unit_check 100696813871559648604951 6 (100696813871559648604950/1419264466124871721) 14175051130583124364019 (lowBits 79 (100696813871559648604950/1419264466124871721)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_3
    · exact check_5
    · exact check_5
    · exact check_11
    · exact check_43
    · exact check_1419264466124871721

#print axioms prime_100696813871559648604951
end A154258.OptimalPrimeGraph
