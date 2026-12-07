import SharpThreeExamples

namespace Erdos142Interval90.SparseMidpoint.SharpMaximal
open Erdos142Interval90.SparseMidpoint

structure Entry where
  word : Nat
  obstructions : Nat

/-- The 12-bit digit for an absent site records 32 times the start plus the step. -/
def digit (e : Entry) (j : Nat) : Nat := (e.obstructions >>> (12*j)) % 4096

def blocks (w j ticket : Nat) : Bool :=
  let a := ticket / 32
  let d := ticket % 32
  decide (0 < d ∧ a+3*d < 90) &&
    [a,a+d,a+2*d,a+3*d].all (fun i => decide (i=j) || w.testBit i)

def good (e : Entry) : Bool :=
  (clean 90 e.word && decide ((List.range 90).countP e.word.testBit = 40)) &&
    (List.range 90).all (fun j => e.word.testBit j || blocks e.word j (digit e j))

theorem cannot_grow {e : Entry} (pass : good e = true) {s : Nat → Bool}
    (free : Free s 90) (includes : ∀ i < 90, e.word.testBit i = true → s i = true) :
    ∀ i < 90, s i = e.word.testBit i := by
  intro j inside
  cases existing : e.word.testBit j with
  | true => exact includes j inside existing
  | false =>
    cases selected : s j with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨_,tested⟩ := Bool.and_eq_true.mp pass
      have obstruction := List.all_eq_true.mp tested j (List.mem_range.mpr inside)
      rw [existing,Bool.false_or] at obstruction
      let a := digit e j / 32
      let d := digit e j % 32
      obtain ⟨rangeTest,sites⟩ := Bool.and_eq_true.mp obstruction
      have room : 0 < d ∧ a+3*d < 90 := of_decide_eq_true rangeTest
      have occupied (i : Nat) (member : i ∈ [a,a+d,a+2*d,a+3*d]) (limit : i < 90) : s i = true := by
        obtain hit | old := Bool.or_eq_true.mp (List.all_eq_true.mp sites i member)
        · have eq : i = j := of_decide_eq_true hit
          simpa only [eq] using selected
        · exact includes i limit old
      exact free a d room.1 room.2 (occupied a (by simp) (by omega))
        (occupied (a+d) (by simp) (by omega))
        (occupied (a+2*d) (by simp) (by omega)) (occupied (a+3*d) (by simp) room.2)

private def entries : List Entry := [
  ⟨1061501869463461210026885998, 512913364224908370783297944901992501187646825021924683011358344451054113223953170099438086610560636579612390578911039558365835985374248386899259112458293562440576648503728336757778726215125351027586779071413854265571976378999903398068111973181232664018466139257540239069025104211692189710536440198839770548100682219521⟩,
  ⟨1146621956070528378192921015, 123750319096663991291073173122453945575541418500921034453077315714468970170302755959516262708683630487371128413890312216882700342594203726896314318595718854279539560274856202090170859526075844802516746561035715458545603571789304786448361664822262853599651532496359917016070714115166896751887750882762911354124763136⟩,
  ⟨1148569944063371589756050459, 123750319096642561019176744673825528826995953376360509222151429912408810534026432998591345454795548023908544148930810998026209731786538596878608543098025506577931154641913124094651685143037052716330399746125766771707054636545201538112695961991661845535322044457033954489932101545608576557043830620031723727910600704⟩,
  ⟨1149704703333611655983382893, 123750319096621130847010527594720808514881210786630484852069292913652936953978573409425062726971743258652863464547619296658721266163649124934556361112511412905139675686850302201895277805288641073232752757994911620572813118710258966298727503272663013421279541712142237685424936430107056482119719365389408189571665920⟩]

private theorem words_eq : sharpWords = entries.map Entry.word := by decide +kernel
set_option maxHeartbeats 0 in
private theorem checked : entries.all good = true := by decide +kernel

theorem maximal {w : Nat} (listed : w ∈ sharpWords) {s : Nat → Bool}
    (free : Free s 90) (known : Known s 90 w) :
    ∀ i < 90, s i = w.testBit i := by
  rw [words_eq] at listed
  obtain ⟨e,member,rfl⟩ := List.mem_map.mp listed
  exact cannot_grow (List.all_eq_true.mp checked e member) free (fun i _ hit => (known i hit).2)

#print axioms maximal
end Erdos142Interval90.SparseMidpoint.SharpMaximal
