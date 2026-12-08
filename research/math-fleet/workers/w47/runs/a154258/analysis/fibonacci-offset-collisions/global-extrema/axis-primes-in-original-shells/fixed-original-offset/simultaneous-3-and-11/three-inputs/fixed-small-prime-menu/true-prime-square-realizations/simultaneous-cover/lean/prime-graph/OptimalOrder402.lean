import ElementaryOrder
import OptimalOrder001
import OptimalOrder010
import OptimalOrder111
import OptimalOrder396
import OptimalOrder401

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_7106946379535714284489086017 : Nat.Prime 7106946379535714284489086017 := by
  apply prime_from_factor_list (F:=7106946379535714284489086016) (w:=3) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,2,2,2,2,7,11,968593,1488918799760245829] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_11
    · exact prime_968593
    · exact prime_1488918799760245829
  · exact power_one (lowBits 95 7106946379535714284489086016) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 7106946379535714284489086017, ((3 : ZMod 7106946379535714284489086017)^(7106946379535714284489086016/2)-1)*v=1 :=
      unit_check 7106946379535714284489086017 3 (7106946379535714284489086016/2) 3553473189767857142244543008 (lowBits 95 (7106946379535714284489086016/2)) (by decide +kernel) (by decide +kernel)
    have check_7 : ∃ v : ZMod 7106946379535714284489086017, ((3 : ZMod 7106946379535714284489086017)^(7106946379535714284489086016/7)-1)*v=1 :=
      unit_check 7106946379535714284489086017 3 (7106946379535714284489086016/7) 19128751590485448017234248 (lowBits 95 (7106946379535714284489086016/7)) (by decide +kernel) (by decide +kernel)
    have check_11 : ∃ v : ZMod 7106946379535714284489086017, ((3 : ZMod 7106946379535714284489086017)^(7106946379535714284489086016/11)-1)*v=1 :=
      unit_check 7106946379535714284489086017 3 (7106946379535714284489086016/11) 1912815682185199148252737688 (lowBits 95 (7106946379535714284489086016/11)) (by decide +kernel) (by decide +kernel)
    have check_968593 : ∃ v : ZMod 7106946379535714284489086017, ((3 : ZMod 7106946379535714284489086017)^(7106946379535714284489086016/968593)-1)*v=1 :=
      unit_check 7106946379535714284489086017 3 (7106946379535714284489086016/968593) 6410822059922014273932960922 (lowBits 95 (7106946379535714284489086016/968593)) (by decide +kernel) (by decide +kernel)
    have check_1488918799760245829 : ∃ v : ZMod 7106946379535714284489086017, ((3 : ZMod 7106946379535714284489086017)^(7106946379535714284489086016/1488918799760245829)-1)*v=1 :=
      unit_check 7106946379535714284489086017 3 (7106946379535714284489086016/1488918799760245829) 4072611157008364578180611200 (lowBits 95 (7106946379535714284489086016/1488918799760245829)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_7
    · exact check_11
    · exact check_968593
    · exact check_1488918799760245829

#print axioms prime_7106946379535714284489086017
end A154258.OptimalPrimeGraph
