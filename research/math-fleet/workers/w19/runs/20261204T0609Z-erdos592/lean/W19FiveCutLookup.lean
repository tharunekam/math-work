/- SPDX-License-Identifier: Apache-2.0
The nine certificate batches are addressed by a seven-digit ternary key.
Check the concrete finite table lookup and then use completeness of the
physical table enumeration to cover every actual five/four-cut record.
-/
import W19FiveCutPart0
import W19FiveCutPart1
import W19FiveCutPart2
import W19FiveCutPart3
import W19FiveCutPart4
import W19FiveCutPart5
import W19FiveCutPart6
import W19FiveCutPart7
import W19FiveCutPart8
import W19BoundedInsideTrace
namespace W19FiveCutLookup
open W19SmallTableLookup W19PhysicalRecordTable W19CertifiedCover W19ExactWord
  W19ActualTraceCover W19ShapeCodec W19MarkedCuts
def batch : ℕ → List Raw
  | 0 => W19FiveCutBatch0.entries
  | 1 => W19FiveCutBatch1.entries
  | 2 => W19FiveCutBatch2.entries
  | 3 => W19FiveCutBatch3.entries
  | 4 => W19FiveCutBatch4.entries
  | 5 => W19FiveCutBatch5.entries
  | 6 => W19FiveCutBatch6.entries
  | 7 => W19FiveCutBatch7.entries
  | 8 => W19FiveCutBatch8.entries
  | _ => []

def raw := (List.range 9).flatMap batch
def entries := W19SmallTableLookup.allEntries++raw.map liftEntry
def rowSet : ℕ → List Table
  | 0 => W19FiveCutPart0.rows
  | 1 => W19FiveCutPart1.rows
  | 2 => W19FiveCutPart2.rows
  | 3 => W19FiveCutPart3.rows
  | 4 => W19FiveCutPart4.rows
  | 5 => W19FiveCutPart5.rows
  | 6 => W19FiveCutPart6.rows
  | 7 => W19FiveCutPart7.rows
  | 8 => W19FiveCutPart8.rows
  | _ => []

private theorem validBatch : ∀ i, (batch i).all (fun e => accepts e.1 e.2.1 e.2.2)=true
  | 0 => W19FiveCutBatch0.checked
  | 1 => W19FiveCutBatch1.checked
  | 2 => W19FiveCutBatch2.checked
  | 3 => W19FiveCutBatch3.checked
  | 4 => W19FiveCutBatch4.checked
  | 5 => W19FiveCutBatch5.checked
  | 6 => W19FiveCutBatch6.checked
  | 7 => W19FiveCutBatch7.checked
  | 8 => W19FiveCutBatch8.checked
  | _+9 => rfl

theorem checked : entries.all Checks=true := by
  simp only [entries,List.all_append,W19SmallTableLookup.checked,Bool.true_and]
  apply List.all_eq_true.mpr
  intro e he
  obtain ⟨old,mem,rfl⟩ := List.mem_map.mp he
  obtain ⟨k,_,one⟩ := List.mem_flatMap.mp mem
  exact List.all_eq_true.mp (validBatch k) old one

theorem complete_check : (W19TableEnumeration.tables 5).all
    (fun l => ((List.range 9).flatMap rowSet).contains l)=true := rfl

private theorem perBatch : ∀ i l, l∈rowSet i →
    (W19TableEnumeration.tables 4).all (W19FiveCutIndex.test (batch i) l)=true
  | 0,l,h => W19FiveCutPart0.coverage l h
  | 1,l,h => W19FiveCutPart1.coverage l h
  | 2,l,h => W19FiveCutPart2.coverage l h
  | 3,l,h => W19FiveCutPart3.coverage l h
  | 4,l,h => W19FiveCutPart4.coverage l h
  | 5,l,h => W19FiveCutPart5.coverage l h
  | 6,l,h => W19FiveCutPart6.coverage l h
  | 7,l,h => W19FiveCutPart7.coverage l h
  | 8,l,h => W19FiveCutPart8.coverage l h
  | _+9,_,h => False.elim (List.not_mem_nil h)

theorem found {l r : Table} (hl : Positive l) (hr : Positive r) (nl : leafCount l=5) (nr : leafCount r=4) :
    ∃ e∈entries,e.leftRecord=digits l ∧ e.rightRecord=digits r := by
  have lp : l∈W19TableEnumeration.tables 5 := nl ▸ W19TableEnumeration.complete hl
  have rp : r∈W19TableEnumeration.tables 4 := nr ▸ W19TableEnumeration.complete hr
  have all : l∈(List.range 9).flatMap rowSet := List.contains_iff_mem.mp (List.all_eq_true.mp complete_check l lp)
  obtain ⟨k,hk,inside⟩ := List.mem_flatMap.mp all
  obtain ⟨e,mem,x,y⟩ := W19FiveCutIndex.hit (List.all_eq_true.mp (perBatch k l inside) r rp)
  have rawMem : e∈raw := List.mem_flatMap.mpr ⟨k,hk,mem⟩
  exact ⟨liftEntry e,List.mem_append_right _ (List.mem_map.mpr ⟨e,rawMem,rfl⟩),x,y⟩

theorem covered {floor : ℕ} (t : Trace floor) (side : t.side=true)
    (low : 2≤t.leftEvents.count .cut) (high : t.leftEvents.count .cut≤5) :
    ∃ e∈entries,Covers e t.label := by
  by_cases old : t.leftEvents.count .cut≤4
  · obtain ⟨e,he,h⟩ := W19BoundedInsideTrace.covered t side low old
    exact ⟨e,List.mem_append_left _ he,h⟩
  obtain ⟨ll,rr⟩ := t.woven.localNumbers
  have sorted : (0::t.allEvents.filterMap Event.number).Pairwise (·<·) :=
    List.pairwise_cons.mpr ⟨fun a ha => (Nat.zero_le floor).trans_lt ((List.pairwise_cons.mp t.sorted).1 a ha),
      (List.pairwise_cons.mp t.sorted).2⟩
  obtain ⟨l,pl,dl,cl⟩ := actual t.leftRead (sorted.sublist (ll.cons_cons 0))
  obtain ⟨r,pr,dr,cr⟩ := actual t.rightRead (sorted.sublist (rr.cons_cons 0))
  have balance := W19ActualCutBalance.inside t side
  obtain ⟨e,mem,x,y⟩ := found pl pr (by omega) (by omega)
  exact ⟨e,mem,dl.trans x.symm,dr.trans y.symm⟩
end W19FiveCutLookup
