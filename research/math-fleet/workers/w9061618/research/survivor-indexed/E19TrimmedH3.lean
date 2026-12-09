import E19RestrictedCensus
import E19TwoPassGreedy
import E19NineParent
import E19RegisteredFresh

namespace E19TrimmedH3
open E19RestrictedCensus E19ProceduralCensus E19CensusInduction E19CensusAdvance
open E19RegisteredFresh E19PaletteTransport E19CensusOrder E19Unordered
open E19TwoPassGreedy

def multiplier (i : Nat) : Nat :=
  match i % 4 with
  | 0 => 1
  | 1 => 7
  | 2 => 5
  | _ => 11

def priorities : List (List Nat) :=
  ((List.range 48).map fun i => (List.range 12).map fun c => (multiplier i*c+i/4)%12) ++
  [[10,1,7,5,6,8,9,3,2,0,11,4]]

def palette (rows : Family) (priority : List Nat) : Bool :=
  let sorted := ordered rows
  let full := E19Packed.keys sorted
  let initialSlots := (full.take (full.length - 12)).map initial
  match fill priority initialSlots.length initialSlots with
  | none => false
  | some slots => E19Packed.Fast.quick 12 (sorted,word slots)

def colorful (rows : Family) : Bool := priorities.any (palette rows)

def Certified (rows : Family) : Prop :=
  ∃ model code, Equivalent 12 rows model ∧ E19Packed.good 12 (model,code) = true

theorem certified_palette {rows : Family} (ok : colorful rows = true) : Certified rows := by
  obtain ⟨order,_,checked⟩ := List.any_eq_true.mp ok
  let full := E19Packed.keys (ordered rows)
  let slots := (full.take (full.length - 12)).map initial
  change (match fill order slots.length slots with
    | none => false
    | some answer => E19Packed.Fast.quick 12 (ordered rows,word answer)) = true at checked
  cases chosen : fill order slots.length slots with
  | none => simp only [chosen] at checked
  | some answer =>
    have h : E19Packed.Fast.quick 12 (ordered rows,word answer) = true := by
      simpa only [chosen] using checked
    exact ⟨_,_,equivalent_of_perm (List.mergeSort_perm rows _).symm,
      E19Packed.Fast.quick_sound 12 _ h⟩

def passed (rule : Nat → Bool) (k : Nat) : Bool :=
  ((List.range k).all fun j => (models rule j).all regular) &&
    (models rule k).all colorful

theorem certify {rule : Nat → Bool} {k : Nat} (ok : passed rule k = true)
    (rows : Family) (legal : Legal rows) (nd : rows.Nodup) (size : rows.length = k)
    (shape : eligible rule rows) : Certified rows := by
  obtain ⟨levels,colors⟩ := Bool.and_eq_true_iff.mp ok
  have reg : ∀ j < k, ∀ p ∈ models rule j, regular p = true := by
    intro j hj p hp
    exact List.all_eq_true.mp (List.all_eq_true.mp levels j (List.mem_range.mpr hj)) p hp
  obtain ⟨p,hp,edge⟩ := E19RestrictedCensus.original reg rows legal nd size shape
  obtain ⟨model,code,eq,good⟩ := certified_palette (List.all_eq_true.mp colors p hp)
  exact ⟨_,_,E19Unordered.trans edge eq,good⟩

def verified : Bool := passed anySize 6 && (passed onlyThree 8 && passed onlyThree 9)

private theorem tailLegal {m : Nat} {rows : Family} (legal : Legal (m::rows)) : Legal rows := by
  cases legal with | extend h _ _ _ _ _ => exact h

private theorem suffixND {xs ys : Family} (nd : (xs ++ ys).Nodup) : ys.Nodup := by
  induction xs with
  | nil => exact nd
  | cons x xs ih => exact ih (List.nodup_cons.mp nd).2

private theorem one_match (m : Nat) :
    ∀ a ∈ [m], ∀ b ∈ [m], a ≠ b → a &&& b = 0 := by
  intro a ha b hb ne
  simp only [List.mem_singleton] at ha hb
  exact False.elim (ne (ha.trans hb.symm))

private theorem six {old : Family} (ok : passed anySize 6 = true) (legal : Legal old)
    (nd : old.Nodup) (size : old.length = 6) : Certified old := by
  exact certify ok old legal nd size (fun _ _ => rfl)

private theorem first {rows : Family} (ok : passed anySize 6 = true) (geo : Geometry rows)
    (rank : rows.length = 6) : Restorable rows := by
  obtain ⟨old,perm,legal⟩ := arrange geo
  obtain ⟨target,code,iso,checked⟩ := six ok legal (perm.nodup geo.distinct)
    (perm.length_eq.symm.trans rank)
  apply E19RegisteredFresh.parent (future := []) (old := old) (model := target) perm _ iso checked
  simp

private theorem middle {rows : Family} (ok : passed anySize 6 = true) (geo : Geometry rows)
    (rank : rows.length = 7 ∨ rows.length = 8) : Restorable rows := by
  obtain ⟨future,old,perm,sixRows,legal,nd,matching⟩ := E19NineParent.decompose_six geo rank
  obtain ⟨_,_,iso,good⟩ := six ok legal nd sixRows
  exact E19RegisteredFresh.parent perm matching iso good

private theorem ninth {rows : Family} (ok : passed onlyThree 8 = true) (geo : Geometry rows)
    (rank : rows.length = 9) : Restorable rows := by
  obtain ⟨orderedRows,perm,legal⟩ := arrange geo
  cases orderedRows with
  | nil => have e := perm.length_eq; simp at e; omega
  | cons m old =>
    have size := perm.length_eq
    have oldSize : old.length = 8 := by simp only [List.length_cons] at size; omega
    have trip := E19TripleParents.tail legal (by rw [←perm.length_eq,rank])
    obtain ⟨_,_,iso,good⟩ := certify ok old (tailLegal legal)
      (List.nodup_cons.mp (perm.nodup geo.distinct)).2 oldSize (triple_eligible trip)
    exact E19RegisteredFresh.parent (future := [m]) perm (one_match m) iso good

private theorem last {rows : Family} (ok : passed onlyThree 9 = true) (geo : Geometry rows)
    (rank : rows.length = 10 ∨ rows.length = 11) : Restorable rows := by
  obtain ⟨future,old,perm,nine,prior,full,nd,matching⟩ := E19NineParent.decompose geo rank
  cases future with
  | nil => have e := perm.length_eq; simp only [List.nil_append] at e; omega
  | cons head more =>
    have n : 9 ≤ ((head::more) ++ old).length := by
      rw [←perm.length_eq]
      omega
    have triples := E19TripleParents.tail full n
    have oldTrip : E19TripleParents.Triples old := by
      intro m hm
      exact triples m (List.mem_append_right _ hm)
    obtain ⟨_,_,iso,good⟩ := certify ok old prior (suffixND nd) nine (triple_eligible oldTrip)
    exact E19RegisteredFresh.parent perm matching iso good

theorem restorable (ok : verified = true) : ∀ rows, Geometry rows → Restorable rows := by
  obtain ⟨sixOK,later⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨eightOK,nineOK⟩ := Bool.and_eq_true_iff.mp later
  apply E19RegisteredFresh.six_through_eleven
  intro rows geo lo hi
  by_cases s : rows.length = 6
  · exact first sixOK geo s
  by_cases m : rows.length = 7 ∨ rows.length = 8
  · exact middle sixOK geo m
  by_cases n : rows.length = 9
  · exact ninth eightOK geo n
  exact last nineOK geo (by omega)

theorem up_to_nine (base : passed anySize 6=true) (eighth : passed onlyThree 8=true)
    {rows : Family} (geo : Geometry rows) (low : 6≤rows.length) (high : rows.length≤9) :
    Restorable rows := by
  by_cases s : rows.length=6
  · exact first base geo s
  by_cases m : rows.length=7 ∨ rows.length=8
  · exact middle base geo m
  exact ninth eighth geo (by omega)

end E19TrimmedH3
#print axioms E19TrimmedH3.restorable
