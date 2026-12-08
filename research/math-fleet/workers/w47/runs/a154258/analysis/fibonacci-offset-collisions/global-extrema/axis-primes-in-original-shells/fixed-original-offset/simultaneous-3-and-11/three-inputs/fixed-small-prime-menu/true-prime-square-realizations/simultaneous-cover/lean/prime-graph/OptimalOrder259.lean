import ElementaryOrder
import OptimalOrder001
import OptimalOrder017
import OptimalOrder254
import OptimalOrder258

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_15520773524395954049 : Nat.Prime 15520773524395954049 := by
  apply prime_from_factor_list (F:=15520773524395954048) (w:=3) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,2,2,2,2,2,13,523,17834393757809] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_523
    · exact prime_17834393757809
  · exact power_one (lowBits 66 15520773524395954048) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 15520773524395954049, ((3 : ZMod 15520773524395954049)^(15520773524395954048/2)-1)*v=1 :=
      unit_check 15520773524395954049 3 (15520773524395954048/2) 7760386762197977024 (lowBits 66 (15520773524395954048/2)) (by decide +kernel) (by decide +kernel)
    have check_13 : ∃ v : ZMod 15520773524395954049, ((3 : ZMod 15520773524395954049)^(15520773524395954048/13)-1)*v=1 :=
      unit_check 15520773524395954049 3 (15520773524395954048/13) 13181039269826511753 (lowBits 66 (15520773524395954048/13)) (by decide +kernel) (by decide +kernel)
    have check_523 : ∃ v : ZMod 15520773524395954049, ((3 : ZMod 15520773524395954049)^(15520773524395954048/523)-1)*v=1 :=
      unit_check 15520773524395954049 3 (15520773524395954048/523) 9416931724456651889 (lowBits 66 (15520773524395954048/523)) (by decide +kernel) (by decide +kernel)
    have check_17834393757809 : ∃ v : ZMod 15520773524395954049, ((3 : ZMod 15520773524395954049)^(15520773524395954048/17834393757809)-1)*v=1 :=
      unit_check 15520773524395954049 3 (15520773524395954048/17834393757809) 11016627636719171089 (lowBits 66 (15520773524395954048/17834393757809)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_13
    · exact check_523
    · exact check_17834393757809

#print axioms prime_15520773524395954049
end A154258.OptimalPrimeGraph
