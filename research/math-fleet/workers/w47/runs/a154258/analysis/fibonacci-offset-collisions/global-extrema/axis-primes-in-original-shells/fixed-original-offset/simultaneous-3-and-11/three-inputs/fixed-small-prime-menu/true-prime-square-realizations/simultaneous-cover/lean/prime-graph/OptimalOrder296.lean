import ElementaryOrder
import OptimalOrder001
import OptimalOrder006
import OptimalOrder295

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_15674119407957338957 : Nat.Prime 15674119407957338957 := by
  apply prime_from_factor_list (F:=15674119407957338956) (w:=2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,29,135121719034114991] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_29
    · exact prime_135121719034114991
  · exact power_one (lowBits 66 15674119407957338956) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 15674119407957338957, ((2 : ZMod 15674119407957338957)^(15674119407957338956/2)-1)*v=1 :=
      unit_check 15674119407957338957 2 (15674119407957338956/2) 7837059703978669478 (lowBits 66 (15674119407957338956/2)) (by decide +kernel) (by decide +kernel)
    have check_29 : ∃ v : ZMod 15674119407957338957, ((2 : ZMod 15674119407957338957)^(15674119407957338956/29)-1)*v=1 :=
      unit_check 15674119407957338957 2 (15674119407957338956/29) 8064686165128939565 (lowBits 66 (15674119407957338956/29)) (by decide +kernel) (by decide +kernel)
    have check_135121719034114991 : ∃ v : ZMod 15674119407957338957, ((2 : ZMod 15674119407957338957)^(15674119407957338956/135121719034114991)-1)*v=1 :=
      unit_check 15674119407957338957 2 (15674119407957338956/135121719034114991) 9360207390982865968 (lowBits 66 (15674119407957338956/135121719034114991)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_29
    · exact check_135121719034114991

#print axioms prime_15674119407957338957
end A154258.OptimalPrimeGraph
