import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder017
import OptimalOrder011
import OptimalOrder244

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_12247427524306611220429 : Nat.Prime 12247427524306611220429 := by
  apply prime_from_factor_list (F:=1061700646812) (w:=1360299124955923652296) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,3,13,13,37,14149217] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_13
    · exact prime_37
    · exact prime_14149217
  · exact power_one (lowBits 42 1061700646812) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 12247427524306611220429, ((1360299124955923652296 : ZMod 12247427524306611220429)^(1061700646812/2)-1)*v=1 :=
      unit_check 12247427524306611220429 1360299124955923652296 (1061700646812/2) 6123713762153305610214 (lowBits 42 (1061700646812/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 12247427524306611220429, ((1360299124955923652296 : ZMod 12247427524306611220429)^(1061700646812/3)-1)*v=1 :=
      unit_check 12247427524306611220429 1360299124955923652296 (1061700646812/3) 9782047850564625366879 (lowBits 42 (1061700646812/3)) (by decide +kernel) (by decide +kernel)
    have check_13 : ∃ v : ZMod 12247427524306611220429, ((1360299124955923652296 : ZMod 12247427524306611220429)^(1061700646812/13)-1)*v=1 :=
      unit_check 12247427524306611220429 1360299124955923652296 (1061700646812/13) 7431584740298898536597 (lowBits 42 (1061700646812/13)) (by decide +kernel) (by decide +kernel)
    have check_37 : ∃ v : ZMod 12247427524306611220429, ((1360299124955923652296 : ZMod 12247427524306611220429)^(1061700646812/37)-1)*v=1 :=
      unit_check 12247427524306611220429 1360299124955923652296 (1061700646812/37) 7861876313477847867785 (lowBits 42 (1061700646812/37)) (by decide +kernel) (by decide +kernel)
    have check_14149217 : ∃ v : ZMod 12247427524306611220429, ((1360299124955923652296 : ZMod 12247427524306611220429)^(1061700646812/14149217)-1)*v=1 :=
      unit_check 12247427524306611220429 1360299124955923652296 (1061700646812/14149217) 3563366362968836171809 (lowBits 42 (1061700646812/14149217)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_3
    · exact check_13
    · exact check_13
    · exact check_37
    · exact check_14149217

#print axioms prime_12247427524306611220429
end A154258.OptimalPrimeGraph
