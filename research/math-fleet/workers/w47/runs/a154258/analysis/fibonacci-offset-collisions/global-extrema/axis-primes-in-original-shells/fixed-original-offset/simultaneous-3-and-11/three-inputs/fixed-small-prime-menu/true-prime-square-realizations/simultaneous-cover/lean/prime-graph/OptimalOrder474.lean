import ElementaryOrder
import OptimalOrder001
import OptimalOrder003
import OptimalOrder466
import OptimalOrder473

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_75057192206516767830027077561 : Nat.Prime 75057192206516767830027077561 := by
  apply prime_from_factor_list (F:=75057192206516767830027077560) (w:=3) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,2,5,21077081,89027024432980980419] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_21077081
    · exact prime_89027024432980980419
  · exact power_one (lowBits 98 75057192206516767830027077560) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 75057192206516767830027077561, ((3 : ZMod 75057192206516767830027077561)^(75057192206516767830027077560/2)-1)*v=1 :=
      unit_check 75057192206516767830027077561 3 (75057192206516767830027077560/2) 37528596103258383915013538780 (lowBits 98 (75057192206516767830027077560/2)) (by decide +kernel) (by decide +kernel)
    have check_5 : ∃ v : ZMod 75057192206516767830027077561, ((3 : ZMod 75057192206516767830027077561)^(75057192206516767830027077560/5)-1)*v=1 :=
      unit_check 75057192206516767830027077561 3 (75057192206516767830027077560/5) 50218048698836781162261957098 (lowBits 98 (75057192206516767830027077560/5)) (by decide +kernel) (by decide +kernel)
    have check_21077081 : ∃ v : ZMod 75057192206516767830027077561, ((3 : ZMod 75057192206516767830027077561)^(75057192206516767830027077560/21077081)-1)*v=1 :=
      unit_check 75057192206516767830027077561 3 (75057192206516767830027077560/21077081) 73274140314651542552848932536 (lowBits 98 (75057192206516767830027077560/21077081)) (by decide +kernel) (by decide +kernel)
    have check_89027024432980980419 : ∃ v : ZMod 75057192206516767830027077561, ((3 : ZMod 75057192206516767830027077561)^(75057192206516767830027077560/89027024432980980419)-1)*v=1 :=
      unit_check 75057192206516767830027077561 3 (75057192206516767830027077560/89027024432980980419) 4001657310467059833125385158 (lowBits 98 (75057192206516767830027077560/89027024432980980419)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_5
    · exact check_21077081
    · exact check_89027024432980980419

#print axioms prime_75057192206516767830027077561
end A154258.OptimalPrimeGraph
