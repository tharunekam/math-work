/- SPDX-License-Identifier: Apache-2.0
The sum of all recorded Architect digits is exactly the number of physically
marked leaves. In particular fixed records carry exact cut counts without
decoding the branching table.
-/
import W19FixedOrEscaping
namespace W19RecordMass
open W19ShapeCodec W19PhysicalRecordTable W19FixedOrEscaping W19ActualTraceCover W19MarkedCuts

private theorem predSum (s : List ℕ) (pos : ∀ k∈s,0<k) :
    (s.map (fun k => k-1)).sum+s.length=s.sum := by
  induction s with
  | nil => rfl
  | cons k s ih =>
    have hk := pos k (by simp)
    have h := ih (fun a ha => pos a (List.mem_cons_of_mem k ha))
    simp only [List.map_cons,List.length_cons,List.sum_cons]
    omega

private def entries (s : List ℕ) := (s.length-1)::s.map (fun k => k-1)

private theorem body (t : Table) (pos : Positive t) :
    t.length + (t.flatMap entries).sum = t.flatten.sum := by
  induction t with
  | nil => rfl
  | cons s t ih =>
    obtain ⟨hne,hs⟩ := pos s (by simp)
    have hp := List.length_pos_iff.mpr hne
    have hpred := predSum s hs
    have htail := ih (fun a ha => pos a (List.mem_cons_of_mem s ha))
    simp only [List.length_cons,List.flatMap_cons,List.sum_append,List.flatten_cons,entries,List.sum_cons]
    omega

theorem digits_sum (t : Table) (pos : Positive t) : (digits t).sum=leafCount t := by
  exact body t pos

theorem trace_sums {floor : ℕ} (t : Trace floor) :
    (record t.label).1.sum=t.leftEvents.count .cut ∧ (record t.label).2.sum=t.rightEvents.count .cut := by
  have zs : (0::t.allEvents.filterMap Event.number).Pairwise (·<·) :=
    List.pairwise_cons.mpr ⟨fun a ha => (Nat.zero_le floor).trans_lt ((List.pairwise_cons.mp t.sorted).1 a ha),
      (List.pairwise_cons.mp t.sorted).2⟩
  obtain ⟨sl,sr⟩ := t.woven.localNumbers
  obtain ⟨l,lp,el,lc⟩ := W19PhysicalRecordTable.actual t.leftRead (zs.sublist (sl.cons_cons 0))
  obtain ⟨r,rp,er,rc⟩ := W19PhysicalRecordTable.actual t.rightRead (zs.sublist (sr.cons_cons 0))
  change (t.leftEvents.filterMap countEvent).sum=_ ∧ (t.rightEvents.filterMap countEvent).sum=_
  rw [el,er,digits_sum l lp,digits_sum r rp]
  exact ⟨lc.symm,rc.symm⟩

end W19RecordMass
