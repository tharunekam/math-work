import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder003
import OptimalOrder075

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_7254032777412226381 : Nat.Prime 7254032777412226381 := by
  apply prime_from_factor_list (F:=7254032777412226380) (w:=2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,3,3,5,40300182096734591] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_40300182096734591
  · exact power_one (lowBits 65 7254032777412226380) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 7254032777412226381, ((2 : ZMod 7254032777412226381)^(7254032777412226380/2)-1)*v=1 :=
      unit_check 7254032777412226381 2 (7254032777412226380/2) 3627016388706113190 (lowBits 65 (7254032777412226380/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 7254032777412226381, ((2 : ZMod 7254032777412226381)^(7254032777412226380/3)-1)*v=1 :=
      unit_check 7254032777412226381 2 (7254032777412226380/3) 3542366264880951355 (lowBits 65 (7254032777412226380/3)) (by decide +kernel) (by decide +kernel)
    have check_5 : ∃ v : ZMod 7254032777412226381, ((2 : ZMod 7254032777412226381)^(7254032777412226380/5)-1)*v=1 :=
      unit_check 7254032777412226381 2 (7254032777412226380/5) 4994105391479517396 (lowBits 65 (7254032777412226380/5)) (by decide +kernel) (by decide +kernel)
    have check_40300182096734591 : ∃ v : ZMod 7254032777412226381, ((2 : ZMod 7254032777412226381)^(7254032777412226380/40300182096734591)-1)*v=1 :=
      unit_check 7254032777412226381 2 (7254032777412226380/40300182096734591) 4196518110341184986 (lowBits 65 (7254032777412226380/40300182096734591)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_3
    · exact check_3
    · exact check_5
    · exact check_40300182096734591

#print axioms prime_7254032777412226381
end A154258.OptimalPrimeGraph
