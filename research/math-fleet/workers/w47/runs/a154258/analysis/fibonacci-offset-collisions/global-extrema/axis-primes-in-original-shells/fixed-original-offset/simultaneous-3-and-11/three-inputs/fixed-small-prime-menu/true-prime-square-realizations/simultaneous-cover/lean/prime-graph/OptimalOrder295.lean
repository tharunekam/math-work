import ElementaryOrder
import OptimalOrder001
import OptimalOrder003
import OptimalOrder225
import OptimalOrder048
import OptimalOrder294

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_135121719034114991 : Nat.Prime 135121719034114991 := by
  apply prime_from_factor_list (F:=21772976270) (w:=45241337274808945) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,5,17,311,411821] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_5
    · exact prime_17
    · exact prime_311
    · exact prime_411821
  · exact power_one (lowBits 37 21772976270) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 135121719034114991, ((45241337274808945 : ZMod 135121719034114991)^(21772976270/2)-1)*v=1 :=
      unit_check 135121719034114991 45241337274808945 (21772976270/2) 67560859517057495 (lowBits 37 (21772976270/2)) (by decide +kernel) (by decide +kernel)
    have check_5 : ∃ v : ZMod 135121719034114991, ((45241337274808945 : ZMod 135121719034114991)^(21772976270/5)-1)*v=1 :=
      unit_check 135121719034114991 45241337274808945 (21772976270/5) 58854319970927157 (lowBits 37 (21772976270/5)) (by decide +kernel) (by decide +kernel)
    have check_17 : ∃ v : ZMod 135121719034114991, ((45241337274808945 : ZMod 135121719034114991)^(21772976270/17)-1)*v=1 :=
      unit_check 135121719034114991 45241337274808945 (21772976270/17) 93424742813991370 (lowBits 37 (21772976270/17)) (by decide +kernel) (by decide +kernel)
    have check_311 : ∃ v : ZMod 135121719034114991, ((45241337274808945 : ZMod 135121719034114991)^(21772976270/311)-1)*v=1 :=
      unit_check 135121719034114991 45241337274808945 (21772976270/311) 44163928952259628 (lowBits 37 (21772976270/311)) (by decide +kernel) (by decide +kernel)
    have check_411821 : ∃ v : ZMod 135121719034114991, ((45241337274808945 : ZMod 135121719034114991)^(21772976270/411821)-1)*v=1 :=
      unit_check 135121719034114991 45241337274808945 (21772976270/411821) 125195512623349694 (lowBits 37 (21772976270/411821)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_5
    · exact check_17
    · exact check_311
    · exact check_411821

#print axioms prime_135121719034114991
end A154258.OptimalPrimeGraph
