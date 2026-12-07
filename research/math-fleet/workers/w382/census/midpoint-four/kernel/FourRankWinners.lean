import FourRankBase

namespace Erdos142Interval90.SparseMidpoint.FourSites
open Erdos142Interval90.SparseMidpoint

private def entries : List (Nat × Nat) := [
  (886002267820316666980952301,2125600446177511791072218188905580093616729041004473375374869754812711784527061841039465652421525618247142971578051949987572352638701847190072371500165954072946718157357449228967891257297965751144748309212843958285795537551928527922264992913661318492453914412650884133912131060891517697107897818791499276367565348000501760),
  (1101124066000004645647690983,126724092662519331327189377598937450292777089214573862905376134647933770366810754882344715247236262220060061259583187363452409684858922192298845071599169442068063217322518949332832472852861315502381636476327579308112724663314195921275621339713562801890069737802120978634667352211863014775871455893177646014042996736),
  (1101124066000004645647690989,126724092662519331327189377598937450292777089214573862905376134647933770366810754882344715247236262220060061259583187363452409684858922192298845071599169442068063217322518949332832472852861315502381637130462447802942945960915447583816084900607671784226586686162460697557782699333502786645591938695502827640282157056),
  (1116043077550530769914672430,126724804627013839784059683287335006983903213002394084034281975142979470536604108638944934317236631329638899891315737741018025907784075322532055469207471776547097019165826267400022847582364098375083644232793168070448030453001447293838544511024611451623694866117681427556639951020434509080223441179629254938936213505)]

private def obstruction (w j code : Nat) : Bool :=
  let a := code / 32
  let d := code % 32
  decide (0 < d ∧ a+3*d < 90) &&
    [a,a+d,a+2*d,a+3*d].all (fun i => decide (i=j) || w.testBit i)

private def checked (p : Nat × Nat) : Bool :=
  (List.range 90).all (fun j => p.1.testBit j || obstruction p.1 j ((p.2 >>> (12*j)) % 4096))

private theorem words_eq : winningWords = entries.map Prod.fst := by decide +kernel

set_option maxHeartbeats 0 in
private theorem blocked : entries.all checked = true := by decide +kernel

theorem winner_cannot_grow {w : Nat} (listed : w ∈ winningWords) {s : Nat → Bool} (free : Free s 90)
    (known : Known s 90 w) : ∀ j < 90, s j = w.testBit j := by
  rw [words_eq] at listed
  obtain ⟨p,listed,rfl⟩ := List.mem_map.mp listed
  have verified := List.all_eq_true.mp blocked p listed
  intro j inside
  cases existing : p.1.testBit j with
  | true => exact (known j existing).2
  | false =>
    cases selected : s j with
    | false => rfl
    | true =>
      exfalso
      have cert := List.all_eq_true.mp verified j (List.mem_range.mpr inside)
      rw [existing,Bool.false_or] at cert
      let ticket := (p.2 >>> (12*j)) % 4096
      let a := ticket/32
      let d := ticket%32
      obtain ⟨rangeTest,sites⟩ := Bool.and_eq_true.mp cert
      have room : 0 < d ∧ a+3*d < 90 := of_decide_eq_true rangeTest
      have occupied (i : Nat) (member : i ∈ [a,a+d,a+2*d,a+3*d]) : s i = true := by
        rcases Bool.or_eq_true.mp (List.all_eq_true.mp sites i member) with hit | old
        · have same : i=j := of_decide_eq_true hit
          simpa only [same] using selected
        · exact (known i old).2
      exact free a d room.1 room.2 (occupied a (by simp)) (occupied (a+d) (by simp))
        (occupied (a+2*d) (by simp)) (occupied (a+3*d) (by simp))

private def correct (w : Nat) : Bool :=
  ((clean 90 w && decide ((List.range 90).countP w.testBit = 40)) &&
    decide ((List.range 45).countP (fun i => w.testBit (45+i)) = 22)) &&
    decide ((List.range 12).countP (fun i => w.testBit (45+i)) = 4)

set_option maxHeartbeats 0 in
private theorem all_ok : winningWords.all correct = true := by decide +kernel

theorem four_distinct : winningWords.Nodup ∧ winningWords.length = 4 := by decide +kernel

theorem winners_are_sharp {w : Nat} (listed : w ∈ winningWords) :
    Free w.testBit 90 ∧ (List.range 90).countP w.testBit = 40 ∧
    (List.range 45).countP (fun i => w.testBit (45+i)) = 22 ∧
    (List.range 12).countP (fun i => w.testBit (45+i)) = 4 := by
  have checked := List.all_eq_true.mp all_ok w listed
  rcases Bool.and_eq_true.mp checked with ⟨first,four⟩
  rcases Bool.and_eq_true.mp first with ⟨base,half⟩
  rcases Bool.and_eq_true.mp base with ⟨cleaned,size⟩
  exact ⟨free_of_clean cleaned,of_decide_eq_true size,of_decide_eq_true half,of_decide_eq_true four⟩

#print axioms winner_cannot_grow
#print axioms four_distinct
#print axioms winners_are_sharp
end Erdos142Interval90.SparseMidpoint.FourSites
