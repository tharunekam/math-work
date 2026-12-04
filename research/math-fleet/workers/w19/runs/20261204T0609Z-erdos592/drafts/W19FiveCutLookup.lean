/- SPDX-License-Identifier: Apache-2.0
The nine certificate batches are addressed by a seven-digit ternary key.
Check the concrete finite table lookup and then use completeness of the
physical table enumeration to cover every actual five/four-cut record.
-/
import W19FiveCutBatch0
import W19FiveCutBatch1
import W19FiveCutBatch2
import W19FiveCutBatch3
import W19FiveCutBatch4
import W19FiveCutBatch5
import W19FiveCutBatch6
import W19FiveCutBatch7
import W19FiveCutBatch8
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
def atPair (l r : Table) : Option Raw :=
  let i := key l r
  if i/243<9 then (batch (i/243))[i%243]? else none

def good (l r : Table) : Bool :=
  match atPair l r with
  | none => false
  | some e => e.1==digits l && e.2.1==digits r

theorem checked : entries.all Checks=true := by
  rw [entries,List.all_append,W19SmallTableLookup.checked]
  apply List.all_eq_true.mpr
  intro e he
  obtain ⟨old,mem,rfl⟩ := List.mem_map.mp he
  obtain ⟨k,hk,one⟩ := List.mem_flatMap.mp mem
  have lt := List.mem_range.mp hk
  change accepts old.1 old.2.1 old.2.2=true
  interval_cases k <;> first
    | exact List.all_eq_true.mp W19FiveCutBatch0.checked _ one
    | exact List.all_eq_true.mp W19FiveCutBatch1.checked _ one
    | exact List.all_eq_true.mp W19FiveCutBatch2.checked _ one
    | exact List.all_eq_true.mp W19FiveCutBatch3.checked _ one
    | exact List.all_eq_true.mp W19FiveCutBatch4.checked _ one
    | exact List.all_eq_true.mp W19FiveCutBatch5.checked _ one
    | exact List.all_eq_true.mp W19FiveCutBatch6.checked _ one
    | exact List.all_eq_true.mp W19FiveCutBatch7.checked _ one
    | exact List.all_eq_true.mp W19FiveCutBatch8.checked _ one

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem complete_check : (W19TableEnumeration.tables 5).all
    (fun l => (W19TableEnumeration.tables 4).all (good l))=true := rfl

theorem found {l r : Table} (hl : Positive l) (hr : Positive r) (nl : leafCount l=5) (nr : leafCount r=4) :
    ∃ e∈entries,e.leftRecord=digits l ∧ e.rightRecord=digits r := by
  have lp : l∈W19TableEnumeration.tables 5 := nl ▸ W19TableEnumeration.complete hl
  have rp : r∈W19TableEnumeration.tables 4 := nr ▸ W19TableEnumeration.complete hr
  have valid := List.all_eq_true.mp (List.all_eq_true.mp complete_check l lp) r rp
  cases pick : atPair l r with
  | none => simp [good,pick] at valid
  | some e =>
    have ids : e.1=digits l ∧ e.2.1=digits r := by simpa [good,pick] using valid
    have mem : e∈raw := by
      unfold atPair at pick
      split at pick
      next small =>
        exact List.mem_flatMap.mpr ⟨_,List.mem_range.mpr small,List.mem_of_getElem? pick⟩
      next => contradiction
    exact ⟨liftEntry e,List.mem_append_right _ (List.mem_map.mpr ⟨e,mem,rfl⟩),ids⟩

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
