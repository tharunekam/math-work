import ElementaryOrder
import OptimalOrder001
import OptimalOrder096
import OptimalOrder446
import OptimalOrder448
import OptimalOrder449

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_13360429867023845339 : Nat.Prime 13360429867023845339 := by
  apply prime_from_factor_list (F:=6582257582) (w:=5446381674731248602) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,61,107,587,859] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_61
    · exact prime_107
    · exact prime_587
    · exact prime_859
  · exact power_one (lowBits 35 6582257582) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 13360429867023845339, ((5446381674731248602 : ZMod 13360429867023845339)^(6582257582/2)-1)*v=1 :=
      unit_check 13360429867023845339 5446381674731248602 (6582257582/2) 6680214933511922669 (lowBits 35 (6582257582/2)) (by decide +kernel) (by decide +kernel)
    have check_61 : ∃ v : ZMod 13360429867023845339, ((5446381674731248602 : ZMod 13360429867023845339)^(6582257582/61)-1)*v=1 :=
      unit_check 13360429867023845339 5446381674731248602 (6582257582/61) 11347302068154831440 (lowBits 35 (6582257582/61)) (by decide +kernel) (by decide +kernel)
    have check_107 : ∃ v : ZMod 13360429867023845339, ((5446381674731248602 : ZMod 13360429867023845339)^(6582257582/107)-1)*v=1 :=
      unit_check 13360429867023845339 5446381674731248602 (6582257582/107) 1873253598444733552 (lowBits 35 (6582257582/107)) (by decide +kernel) (by decide +kernel)
    have check_587 : ∃ v : ZMod 13360429867023845339, ((5446381674731248602 : ZMod 13360429867023845339)^(6582257582/587)-1)*v=1 :=
      unit_check 13360429867023845339 5446381674731248602 (6582257582/587) 332496972493738139 (lowBits 35 (6582257582/587)) (by decide +kernel) (by decide +kernel)
    have check_859 : ∃ v : ZMod 13360429867023845339, ((5446381674731248602 : ZMod 13360429867023845339)^(6582257582/859)-1)*v=1 :=
      unit_check 13360429867023845339 5446381674731248602 (6582257582/859) 1602408319521384100 (lowBits 35 (6582257582/859)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_61
    · exact check_107
    · exact check_587
    · exact check_859

#print axioms prime_13360429867023845339
end A154258.OptimalPrimeGraph
