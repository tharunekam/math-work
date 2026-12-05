import CanonicalMirror280
import OnlyOneMismatch
import Mirror280Witness
import Pure280Case0
import Pure280Case1
import Pure280Case2
import Pure280Case3
import Pure280Case4
import Pure280Case5
import Pure280Case6
import Pure280Case7
import Pure280Case8

namespace Green17Mirror280
theorem pure_refuted : reflected.Unsat := by
  apply all_of_nine
  intro i
  fin_cases i
  · exact C0.checked
  · exact C1.checked
  · exact C2.checked
  · exact C3.checked
  · exact C4.checked
  · exact C5.checked
  · exact C6.checked
  · exact C7.checked
  · exact C8.checked

theorem unconditional_gap (r : Fin 278 → Bool)
    (hr : Green17Dyadic.RedFree r) (hb : Green17Dyadic.BlueFree r)
    (bad : ¬Green17Dyadic.Conclusion r) :
    ∃ a d : Nat, 0<d ∧ a+16*d<278 ∧
      (∀ t : Fin 17, common r (a+t.val*d)=false) ∧
      ∃ i j : Fin 17, i≠j ∧ bit r (a+i.val*d)=true ∧ bit r (277-(a+i.val*d))=false ∧
        bit r (a+j.val*d)=false ∧ bit r (277-(a+j.val*d))=true :=
  oriented_gap pure_refuted r hr hb bad

theorem only_33_possible (r : Fin 278 → Bool)
    (hr : Green17Dyadic.RedFree r) (hb : Green17Dyadic.BlueFree r)
    (bad : ¬Green17Dyadic.Conclusion r) (h : Fin 139)
    (sole : ∀ n, n<278 → bit r n ≠ bit r (277-n) → n=h.val ∨ n=277-h.val) :
    h.val∈eligible := unique_mismatch_candidates pure_refuted r hr hb bad h sole

theorem pure_symmetric_original (r : Fin 278 → Bool)
    (hr : Green17Dyadic.RedFree r) (hb : Green17Dyadic.BlueFree r)
    (sym : ∀i, i<278 → bit r (277-i)=bit r i) :
    Green17Dyadic.Conclusion r ∧ Blocked 16 (bit r) false :=
  original_without_tail pure_refuted r hr hb sym
#print axioms pure_refuted
#print axioms unconditional_gap
#print axioms only_33_possible
#print axioms pure_symmetric_original
end Green17Mirror280
