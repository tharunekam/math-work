import ElementaryOrder
import OptimalOrder001
import OptimalOrder017
import OptimalOrder408
import OptimalOrder409
import OptimalOrder410

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_13757591789536401092963 : Nat.Prime 13757591789536401092963 := by
  apply prime_from_factor_list (F:=1037168965846) (w:=13256663813748999483651) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,13,293,4703,28949] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_13
    · exact prime_293
    · exact prime_4703
    · exact prime_28949
  · exact power_one (lowBits 42 1037168965846) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 13757591789536401092963, ((13256663813748999483651 : ZMod 13757591789536401092963)^(1037168965846/2)-1)*v=1 :=
      unit_check 13757591789536401092963 13256663813748999483651 (1037168965846/2) 6878795894768200546481 (lowBits 42 (1037168965846/2)) (by decide +kernel) (by decide +kernel)
    have check_13 : ∃ v : ZMod 13757591789536401092963, ((13256663813748999483651 : ZMod 13757591789536401092963)^(1037168965846/13)-1)*v=1 :=
      unit_check 13757591789536401092963 13256663813748999483651 (1037168965846/13) 6743387399765021664870 (lowBits 42 (1037168965846/13)) (by decide +kernel) (by decide +kernel)
    have check_293 : ∃ v : ZMod 13757591789536401092963, ((13256663813748999483651 : ZMod 13757591789536401092963)^(1037168965846/293)-1)*v=1 :=
      unit_check 13757591789536401092963 13256663813748999483651 (1037168965846/293) 3506447239361381582697 (lowBits 42 (1037168965846/293)) (by decide +kernel) (by decide +kernel)
    have check_4703 : ∃ v : ZMod 13757591789536401092963, ((13256663813748999483651 : ZMod 13757591789536401092963)^(1037168965846/4703)-1)*v=1 :=
      unit_check 13757591789536401092963 13256663813748999483651 (1037168965846/4703) 10387497145458726261122 (lowBits 42 (1037168965846/4703)) (by decide +kernel) (by decide +kernel)
    have check_28949 : ∃ v : ZMod 13757591789536401092963, ((13256663813748999483651 : ZMod 13757591789536401092963)^(1037168965846/28949)-1)*v=1 :=
      unit_check 13757591789536401092963 13256663813748999483651 (1037168965846/28949) 7217424792493477599608 (lowBits 42 (1037168965846/28949)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_13
    · exact check_293
    · exact check_4703
    · exact check_28949

#print axioms prime_13757591789536401092963
end A154258.OptimalPrimeGraph
