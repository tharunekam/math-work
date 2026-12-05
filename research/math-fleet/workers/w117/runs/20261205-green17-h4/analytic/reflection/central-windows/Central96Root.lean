import Central96FC0
import Central96FC1
import Central96FC2
import Central96FC3
import Central96FC4
import Central96FC5
import Central96FC6
import Central96FC7
import Central96FC8
import CentralBridge

namespace Green17Mirror280.Central
open Green17Mirror280 Green17Dyadic

theorem empty96 : (original 96 false).Unsat := by
  apply nine_exhaust (by decide)
  intro i
  fin_cases i
  · exact T96FC0.checked
  · exact T96FC1.checked
  · exact T96FC2.checked
  · exact T96FC3.checked
  · exact T96FC4.checked
  · exact T96FC5.checked
  · exact T96FC6.checked
  · exact T96FC7.checked
  · exact T96FC8.checked

theorem original_mismatch_96 (r : Fin 278 → Bool) (red : RedFree r) (blue : BlueFree r)
    (bad : ¬Conclusion r) : ∃ i : Fin 139, 96≤i.val ∧ bit r i.val≠bit r (277-i.val) :=
  localize empty96 r red blue (by intro h; contradiction) bad

theorem original_red_gap_96 (r : Fin 278 → Bool) (red : RedFree r) (blue : BlueFree r)
    (bad : ¬Conclusion r) :
    ∃ a d : Nat, 0<d ∧ a+16*d<278 ∧ (∃ j : Fin 17, bit r (a+j.val*d)=true) ∧
      ∀ j : Fin 17, bit r (a+j.val*d)=true →
        96≤a+j.val*d ∧ 96≤277-(a+j.val*d) ∧ bit r (277-(a+j.val*d))=false :=
  central_gap empty96 r red blue (by intro h; contradiction) bad

#print axioms original_mismatch_96
#print axioms original_red_gap_96
end Green17Mirror280.Central
