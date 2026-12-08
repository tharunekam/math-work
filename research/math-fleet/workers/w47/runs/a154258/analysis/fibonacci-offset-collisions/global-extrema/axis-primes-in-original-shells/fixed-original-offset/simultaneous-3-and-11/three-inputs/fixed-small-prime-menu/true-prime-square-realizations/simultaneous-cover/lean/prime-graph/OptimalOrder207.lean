import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder010
import OptimalOrder111
import OptimalOrder205
import OptimalOrder206

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_1233796608591979279 : Nat.Prime 1233796608591979279 := by
  apply prime_from_factor_list (F:=834379822122) (w:=467551592749068521) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,3,7,11,149,12120919] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_149
    · exact prime_12120919
  · exact power_one (lowBits 42 834379822122) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 1233796608591979279, ((467551592749068521 : ZMod 1233796608591979279)^(834379822122/2)-1)*v=1 :=
      unit_check 1233796608591979279 467551592749068521 (834379822122/2) 616898304295989639 (lowBits 42 (834379822122/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 1233796608591979279, ((467551592749068521 : ZMod 1233796608591979279)^(834379822122/3)-1)*v=1 :=
      unit_check 1233796608591979279 467551592749068521 (834379822122/3) 1033520454031285444 (lowBits 42 (834379822122/3)) (by decide +kernel) (by decide +kernel)
    have check_7 : ∃ v : ZMod 1233796608591979279, ((467551592749068521 : ZMod 1233796608591979279)^(834379822122/7)-1)*v=1 :=
      unit_check 1233796608591979279 467551592749068521 (834379822122/7) 1054874795314980834 (lowBits 42 (834379822122/7)) (by decide +kernel) (by decide +kernel)
    have check_11 : ∃ v : ZMod 1233796608591979279, ((467551592749068521 : ZMod 1233796608591979279)^(834379822122/11)-1)*v=1 :=
      unit_check 1233796608591979279 467551592749068521 (834379822122/11) 602736278894377749 (lowBits 42 (834379822122/11)) (by decide +kernel) (by decide +kernel)
    have check_149 : ∃ v : ZMod 1233796608591979279, ((467551592749068521 : ZMod 1233796608591979279)^(834379822122/149)-1)*v=1 :=
      unit_check 1233796608591979279 467551592749068521 (834379822122/149) 958932993983944077 (lowBits 42 (834379822122/149)) (by decide +kernel) (by decide +kernel)
    have check_12120919 : ∃ v : ZMod 1233796608591979279, ((467551592749068521 : ZMod 1233796608591979279)^(834379822122/12120919)-1)*v=1 :=
      unit_check 1233796608591979279 467551592749068521 (834379822122/12120919) 570306450281265221 (lowBits 42 (834379822122/12120919)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_3
    · exact check_7
    · exact check_11
    · exact check_149
    · exact check_12120919

#print axioms prime_1233796608591979279
end A154258.OptimalPrimeGraph
