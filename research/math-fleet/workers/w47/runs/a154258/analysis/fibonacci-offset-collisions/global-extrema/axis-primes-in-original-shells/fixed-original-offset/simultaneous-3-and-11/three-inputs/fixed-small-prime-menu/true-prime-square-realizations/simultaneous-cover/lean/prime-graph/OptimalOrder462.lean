import ElementaryOrder
import OptimalOrder001
import OptimalOrder003
import OptimalOrder458
import OptimalOrder459
import OptimalOrder461

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_1067239521662085598423811 : Nat.Prime 1067239521662085598423811 := by
  apply prime_from_factor_list (F:=1067239521662085598423810) (w:=2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,5,1871,26756111,2131891622701] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_5
    · exact prime_1871
    · exact prime_26756111
    · exact prime_2131891622701
  · exact power_one (lowBits 82 1067239521662085598423810) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 1067239521662085598423811, ((2 : ZMod 1067239521662085598423811)^(1067239521662085598423810/2)-1)*v=1 :=
      unit_check 1067239521662085598423811 2 (1067239521662085598423810/2) 533619760831042799211905 (lowBits 82 (1067239521662085598423810/2)) (by decide +kernel) (by decide +kernel)
    have check_5 : ∃ v : ZMod 1067239521662085598423811, ((2 : ZMod 1067239521662085598423811)^(1067239521662085598423810/5)-1)*v=1 :=
      unit_check 1067239521662085598423811 2 (1067239521662085598423810/5) 488096393504543196456109 (lowBits 82 (1067239521662085598423810/5)) (by decide +kernel) (by decide +kernel)
    have check_1871 : ∃ v : ZMod 1067239521662085598423811, ((2 : ZMod 1067239521662085598423811)^(1067239521662085598423810/1871)-1)*v=1 :=
      unit_check 1067239521662085598423811 2 (1067239521662085598423810/1871) 217644982869527623988936 (lowBits 82 (1067239521662085598423810/1871)) (by decide +kernel) (by decide +kernel)
    have check_26756111 : ∃ v : ZMod 1067239521662085598423811, ((2 : ZMod 1067239521662085598423811)^(1067239521662085598423810/26756111)-1)*v=1 :=
      unit_check 1067239521662085598423811 2 (1067239521662085598423810/26756111) 297595087063079457285384 (lowBits 82 (1067239521662085598423810/26756111)) (by decide +kernel) (by decide +kernel)
    have check_2131891622701 : ∃ v : ZMod 1067239521662085598423811, ((2 : ZMod 1067239521662085598423811)^(1067239521662085598423810/2131891622701)-1)*v=1 :=
      unit_check 1067239521662085598423811 2 (1067239521662085598423810/2131891622701) 729400015066711965612411 (lowBits 82 (1067239521662085598423810/2131891622701)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_5
    · exact check_1871
    · exact check_26756111
    · exact check_2131891622701

#print axioms prime_1067239521662085598423811
end A154258.OptimalPrimeGraph
