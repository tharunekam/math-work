import Mask15P00
import Mask15P01
import Mask15P02
import Mask15P03
import Mask15P04
import Mask15P05
import Mask15P06
import Mask15P07
import Mask15P08
import Mask15P09
import Mask15P10
import Mask15P11
import Mask15P12
import Mask15P13
import Mask15P14
import Mask15P15
import Mask15P16
import Mask15P17
import Mask15P18

namespace Green17Signature15

theorem all_masks : evenMasks.all good=true := by
  simp only [evenMasks,List.all_append,page0,page1,page2,page3,page4,page5,page6,page7,page8,page9,page10,page11,page12,page13,page14,page15,page16,page17,page18,Bool.true_and]

theorem incompatible {e o : Nat} (ev : e∈evenMasks) (od : o∈oddMasks) : Miss e o=true :=
  List.all_eq_true.mp (List.all_eq_true.mp all_masks e ev) o od

theorem excludes_original (f : Nat → Bool)
    (original : ∀ a d : Nat, 0<d → a+16*d<278 → ∃ j : Nat, j<17 ∧ f (a+j*d)=true)
    (ev : ∃ e∈evenMasks, Below (fun i => f (2*i)) 0 e)
    (od : ∃ o∈oddMasks, Below (fun i => f (2*i+1)) 1 o) : False := by
  obtain ⟨e,me,he⟩ := ev
  obtain ⟨o,mo,ho⟩ := od
  obtain ⟨j,mem,bits⟩ := List.any_eq_true.mp (incompatible me mo)
  have bound := List.mem_range.mp mem
  change ((!e.testBit j) && (!o.testBit j))=true at bits
  rw [Bool.and_eq_true] at bits
  obtain ⟨a,b⟩ := bits
  rcases partitions f original ⟨j,bound⟩ with l|r
  · have bad : e.testBit j=true := he ⟨j,bound⟩ l
    simp [bad] at a
  · have bad : o.testBit j=true := ho ⟨j,bound⟩ r
    simp [bad] at b

#print axioms incompatible
#print axioms excludes_original
end Green17Signature15
