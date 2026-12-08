import ElementaryOrder
import OptimalOrder001
import OptimalOrder003
import OptimalOrder020
import OptimalOrder425

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_201701350425881 : Nat.Prime 201701350425881 := by
  apply prime_from_factor_list (F:=201701350425880) (w:=3) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,2,5,23,219240598289] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_23
    · exact prime_219240598289
  · exact power_one (lowBits 50 201701350425880) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 201701350425881, ((3 : ZMod 201701350425881)^(201701350425880/2)-1)*v=1 :=
      unit_check 201701350425881 3 (201701350425880/2) 100850675212940 (lowBits 50 (201701350425880/2)) (by decide +kernel) (by decide +kernel)
    have check_5 : ∃ v : ZMod 201701350425881, ((3 : ZMod 201701350425881)^(201701350425880/5)-1)*v=1 :=
      unit_check 201701350425881 3 (201701350425880/5) 29863808724536 (lowBits 50 (201701350425880/5)) (by decide +kernel) (by decide +kernel)
    have check_23 : ∃ v : ZMod 201701350425881, ((3 : ZMod 201701350425881)^(201701350425880/23)-1)*v=1 :=
      unit_check 201701350425881 3 (201701350425880/23) 97668487089773 (lowBits 50 (201701350425880/23)) (by decide +kernel) (by decide +kernel)
    have check_219240598289 : ∃ v : ZMod 201701350425881, ((3 : ZMod 201701350425881)^(201701350425880/219240598289)-1)*v=1 :=
      unit_check 201701350425881 3 (201701350425880/219240598289) 153606711098637 (lowBits 50 (201701350425880/219240598289)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_5
    · exact check_23
    · exact check_219240598289

#print axioms prime_201701350425881
end A154258.OptimalPrimeGraph
