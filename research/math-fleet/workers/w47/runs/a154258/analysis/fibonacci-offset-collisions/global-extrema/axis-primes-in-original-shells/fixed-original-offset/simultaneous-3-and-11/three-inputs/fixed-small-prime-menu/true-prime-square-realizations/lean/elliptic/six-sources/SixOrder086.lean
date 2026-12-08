import ElementaryOrder
import SixOrder001
import SixOrder004
import SixOrder082
import SixOrder085

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.SixPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_1451594107925149376863 : Nat.Prime 1451594107925149376863 := by
  apply prime_from_factor_list (F:=1451594107925149376862) (w:=5) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,3,3,48276043,1670479022213] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_48276043
    · exact prime_1670479022213
  · exact power_one (lowBits 73 1451594107925149376862) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 1451594107925149376863, ((5 : ZMod 1451594107925149376863)^(1451594107925149376862/2)-1)*v=1 :=
      unit_check 1451594107925149376863 5 (1451594107925149376862/2) 725797053962574688431 (lowBits 73 (1451594107925149376862/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 1451594107925149376863, ((5 : ZMod 1451594107925149376863)^(1451594107925149376862/3)-1)*v=1 :=
      unit_check 1451594107925149376863 5 (1451594107925149376862/3) 1089962751811240729114 (lowBits 73 (1451594107925149376862/3)) (by decide +kernel) (by decide +kernel)
    have check_48276043 : ∃ v : ZMod 1451594107925149376863, ((5 : ZMod 1451594107925149376863)^(1451594107925149376862/48276043)-1)*v=1 :=
      unit_check 1451594107925149376863 5 (1451594107925149376862/48276043) 296820530982363303575 (lowBits 73 (1451594107925149376862/48276043)) (by decide +kernel) (by decide +kernel)
    have check_1670479022213 : ∃ v : ZMod 1451594107925149376863, ((5 : ZMod 1451594107925149376863)^(1451594107925149376862/1670479022213)-1)*v=1 :=
      unit_check 1451594107925149376863 5 (1451594107925149376862/1670479022213) 903844192534690359114 (lowBits 73 (1451594107925149376862/1670479022213)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_3
    · exact check_3
    · exact check_48276043
    · exact check_1670479022213

#print axioms prime_1451594107925149376863
end A154258.SixPrimeGraph
