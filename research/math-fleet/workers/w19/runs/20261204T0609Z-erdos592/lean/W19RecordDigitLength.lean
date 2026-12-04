/- SPDX-License-Identifier: Apache-2.0
The entire physical Architect record has one header, one digit per group
and one digit per block, including when the table is empty.
-/
import W19RecordMass
namespace W19RecordDigitLength
open W19PhysicalRecordTable W19ShapeCodec W19FixedOrEscaping W19ActualTraceCover W19MarkedCuts
  W19CursorTransfer W19ControlShape

theorem digits_length (t : Table) : (digits t).length=1+t.length+t.flatten.length := by
  let body (g : List ℕ) := (g.length-1)::g.map (fun k => k-1)
  have h : (t.flatMap body).length=t.length+t.flatten.length := by
    induction t with
    | nil => rfl
    | cons g t ih =>
      simp only [List.flatMap_cons,List.length_append,body,List.length_cons,List.length_map,
        List.flatten_cons,ih]
      omega
  change (t.flatMap body).length+1=_
  omega

theorem groups_le_blocks (t : Table) (pos : Positive t) : t.length≤t.flatten.length := by
  induction t with
  | nil => rfl
  | cons g t ih =>
    have nonempty := List.length_pos_iff.mpr (pos g List.mem_cons_self).1
    have tail := ih (fun a ha => pos a (List.mem_cons_of_mem g ha))
    simp only [List.length_cons,List.flatten_cons,List.length_append]
    omega

theorem blocks_le_leaves (t : Table) (pos : Positive t) : t.flatten.length≤leafCount t := by
  have groupBound (g : List ℕ) (pg : ∀ a∈g,0<a) : g.length≤g.sum := by
    induction g with
    | nil => rfl
    | cons a g ih =>
      have first := pg a List.mem_cons_self
      have rest := ih (fun b hb => pg b (List.mem_cons_of_mem a hb))
      simp only [List.length_cons,List.sum_cons]
      omega
  change t.flatten.length≤t.flatten.sum
  exact groupBound _ (fun a ha => by
    obtain ⟨g,hg,member⟩ := List.mem_flatten.mp ha
    exact (pos g hg).2 a member)

theorem digits_bound (t : Table) (pos : Positive t) : (digits t).length≤2*leafCount t+1 := by
  rw [digits_length]
  have := groups_le_blocks t pos
  have := blocks_le_leaves t pos
  omega

theorem actual_bound {s : List Event} {x : Value 3} (hr : Reads (root 2) s x)
    (hs : (0::s.filterMap Event.number).Pairwise (·<·)) :
    (s.filterMap countEvent).length≤2*(s.filterMap countEvent).sum+1 := by
  obtain ⟨t,pos,eq,_⟩ := W19PhysicalRecordTable.actual hr hs
  rw [eq,W19RecordMass.digits_sum t pos]
  exact digits_bound t pos

theorem trace_lengths {floor : ℕ} (t : Trace floor) :
    (record t.label).1.length≤2*t.leftEvents.count .cut+1 ∧
    (record t.label).2.length≤2*t.rightEvents.count .cut+1 := by
  obtain ⟨leftMass,rightMass⟩ := W19RecordMass.trace_sums t
  rw [←leftMass,←rightMass]
  have zs : (0::t.allEvents.filterMap Event.number).Pairwise (·<·) :=
    List.pairwise_cons.mpr ⟨fun a ha => (Nat.zero_le floor).trans_lt ((List.pairwise_cons.mp t.sorted).1 a ha),
      (List.pairwise_cons.mp t.sorted).2⟩
  obtain ⟨sl,sr⟩ := t.woven.localNumbers
  exact ⟨actual_bound t.leftRead (zs.sublist (sl.cons_cons 0)),
    actual_bound t.rightRead (zs.sublist (sr.cons_cons 0))⟩

end W19RecordDigitLength
