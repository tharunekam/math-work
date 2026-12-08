import ElementaryOrder
import OptimalOrder001
import OptimalOrder265
import OptimalOrder376
import OptimalOrder381

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_133268320575276217577314259 : Nat.Prime 133268320575276217577314259 := by
  apply prime_from_factor_list (F:=133268320575276217577314258) (w:=2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,89,25383649,29495303460829489] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_89
    · exact prime_25383649
    · exact prime_29495303460829489
  · exact power_one (lowBits 89 133268320575276217577314258) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 133268320575276217577314259, ((2 : ZMod 133268320575276217577314259)^(133268320575276217577314258/2)-1)*v=1 :=
      unit_check 133268320575276217577314259 2 (133268320575276217577314258/2) 66634160287638108788657129 (lowBits 89 (133268320575276217577314258/2)) (by decide +kernel) (by decide +kernel)
    have check_89 : ∃ v : ZMod 133268320575276217577314259, ((2 : ZMod 133268320575276217577314259)^(133268320575276217577314258/89)-1)*v=1 :=
      unit_check 133268320575276217577314259 2 (133268320575276217577314258/89) 112571374126371489203648735 (lowBits 89 (133268320575276217577314258/89)) (by decide +kernel) (by decide +kernel)
    have check_25383649 : ∃ v : ZMod 133268320575276217577314259, ((2 : ZMod 133268320575276217577314259)^(133268320575276217577314258/25383649)-1)*v=1 :=
      unit_check 133268320575276217577314259 2 (133268320575276217577314258/25383649) 81632501834735052017172296 (lowBits 89 (133268320575276217577314258/25383649)) (by decide +kernel) (by decide +kernel)
    have check_29495303460829489 : ∃ v : ZMod 133268320575276217577314259, ((2 : ZMod 133268320575276217577314259)^(133268320575276217577314258/29495303460829489)-1)*v=1 :=
      unit_check 133268320575276217577314259 2 (133268320575276217577314258/29495303460829489) 124580614961239778672796473 (lowBits 89 (133268320575276217577314258/29495303460829489)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_89
    · exact check_25383649
    · exact check_29495303460829489

#print axioms prime_133268320575276217577314259
end A154258.OptimalPrimeGraph
