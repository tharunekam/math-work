import ElementaryOrder
import OptimalOrder001
import OptimalOrder189
import OptimalOrder190
import OptimalOrder195

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_483188516922055733 : Nat.Prime 483188516922055733 := by
  apply prime_from_factor_list (F:=483188516922055732) (w:=2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,163,3833,193343773127] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_163
    · exact prime_3833
    · exact prime_193343773127
  · exact power_one (lowBits 61 483188516922055732) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 483188516922055733, ((2 : ZMod 483188516922055733)^(483188516922055732/2)-1)*v=1 :=
      unit_check 483188516922055733 2 (483188516922055732/2) 241594258461027866 (lowBits 61 (483188516922055732/2)) (by decide +kernel) (by decide +kernel)
    have check_163 : ∃ v : ZMod 483188516922055733, ((2 : ZMod 483188516922055733)^(483188516922055732/163)-1)*v=1 :=
      unit_check 483188516922055733 2 (483188516922055732/163) 381541250188253855 (lowBits 61 (483188516922055732/163)) (by decide +kernel) (by decide +kernel)
    have check_3833 : ∃ v : ZMod 483188516922055733, ((2 : ZMod 483188516922055733)^(483188516922055732/3833)-1)*v=1 :=
      unit_check 483188516922055733 2 (483188516922055732/3833) 197055271813660664 (lowBits 61 (483188516922055732/3833)) (by decide +kernel) (by decide +kernel)
    have check_193343773127 : ∃ v : ZMod 483188516922055733, ((2 : ZMod 483188516922055733)^(483188516922055732/193343773127)-1)*v=1 :=
      unit_check 483188516922055733 2 (483188516922055732/193343773127) 411220089743579400 (lowBits 61 (483188516922055732/193343773127)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_163
    · exact check_3833
    · exact check_193343773127

#print axioms prime_483188516922055733
end A154258.OptimalPrimeGraph
