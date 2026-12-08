import ElementaryOrder
import OptimalOrder001
import OptimalOrder010
import OptimalOrder193

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_13810269509 : Nat.Prime 13810269509 := by
  apply prime_from_factor_list (F:=13810269508) (w:=2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,7,493223911] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_493223911
  · exact power_one (lowBits 36 13810269508) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 13810269509, ((2 : ZMod 13810269509)^(13810269508/2)-1)*v=1 :=
      unit_check 13810269509 2 (13810269508/2) 6905134754 (lowBits 36 (13810269508/2)) (by decide +kernel) (by decide +kernel)
    have check_7 : ∃ v : ZMod 13810269509, ((2 : ZMod 13810269509)^(13810269508/7)-1)*v=1 :=
      unit_check 13810269509 2 (13810269508/7) 3781970661 (lowBits 36 (13810269508/7)) (by decide +kernel) (by decide +kernel)
    have check_493223911 : ∃ v : ZMod 13810269509, ((2 : ZMod 13810269509)^(13810269508/493223911)-1)*v=1 :=
      unit_check 13810269509 2 (13810269508/493223911) 13461416987 (lowBits 36 (13810269508/493223911)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_7
    · exact check_493223911

#print axioms prime_13810269509
end A154258.OptimalPrimeGraph
