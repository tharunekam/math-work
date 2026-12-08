import ElementaryOrder
import SixOrder001
import SixOrder004
import SixOrder080
import SixOrder081
import SixOrder086

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.SixPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_65164962692975805826133797 : Nat.Prime 65164962692975805826133797 := by
  apply prime_from_factor_list (F:=65164962692975805826133796) (w:=2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,3,3,29,43,1451594107925149376863] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_29
    · exact prime_43
    · exact prime_1451594107925149376863
  · exact power_one (lowBits 88 65164962692975805826133796) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 65164962692975805826133797, ((2 : ZMod 65164962692975805826133797)^(65164962692975805826133796/2)-1)*v=1 :=
      unit_check 65164962692975805826133797 2 (65164962692975805826133796/2) 32582481346487902913066898 (lowBits 88 (65164962692975805826133796/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 65164962692975805826133797, ((2 : ZMod 65164962692975805826133797)^(65164962692975805826133796/3)-1)*v=1 :=
      unit_check 65164962692975805826133797 2 (65164962692975805826133796/3) 57141438330563754346611117 (lowBits 88 (65164962692975805826133796/3)) (by decide +kernel) (by decide +kernel)
    have check_29 : ∃ v : ZMod 65164962692975805826133797, ((2 : ZMod 65164962692975805826133797)^(65164962692975805826133796/29)-1)*v=1 :=
      unit_check 65164962692975805826133797 2 (65164962692975805826133796/29) 33081962608636990012006722 (lowBits 88 (65164962692975805826133796/29)) (by decide +kernel) (by decide +kernel)
    have check_43 : ∃ v : ZMod 65164962692975805826133797, ((2 : ZMod 65164962692975805826133797)^(65164962692975805826133796/43)-1)*v=1 :=
      unit_check 65164962692975805826133797 2 (65164962692975805826133796/43) 59382116372906117771821568 (lowBits 88 (65164962692975805826133796/43)) (by decide +kernel) (by decide +kernel)
    have check_1451594107925149376863 : ∃ v : ZMod 65164962692975805826133797, ((2 : ZMod 65164962692975805826133797)^(65164962692975805826133796/1451594107925149376863)-1)*v=1 :=
      unit_check 65164962692975805826133797 2 (65164962692975805826133796/1451594107925149376863) 27059463758136954989527586 (lowBits 88 (65164962692975805826133796/1451594107925149376863)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_3
    · exact check_3
    · exact check_29
    · exact check_43
    · exact check_1451594107925149376863

#print axioms prime_65164962692975805826133797
end A154258.SixPrimeGraph
