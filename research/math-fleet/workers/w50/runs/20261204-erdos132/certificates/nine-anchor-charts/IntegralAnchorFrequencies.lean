import IntegralAnchor

namespace Erdos132.IntegralAnchor

theorem Datum.profile_checked {d : Datum} (check : d.histograms=true) {r : Profile}
    (hr : r∈d.profiles) : r.correct d=true := by
  obtain ⟨c,_⟩ := Bool.and_eq_true_iff.mp check
  obtain ⟨b,_⟩ := Bool.and_eq_true_iff.mp c
  obtain ⟨a,_⟩ := Bool.and_eq_true_iff.mp b
  exact List.all_eq_true.mp a r hr

theorem Profile.counts_eq {d : Datum} {r : Profile} (h : r.correct d=true) :
    r.counts=d.lengths.map (fun v => (d.sites.map (distance d r.point)).count v) := by
  obtain ⟨a,_⟩ := Bool.and_eq_true_iff.mp h
  exact eq_of_beq (Bool.and_eq_true_iff.mp a).1

theorem Profile.old_count {d : Datum} {r : Profile} (h : r.correct d=true)
    {i : Nat} (hi : i<d.lengths.length) :
    r.counts.getD i 0=(d.sites.map (distance d r.point)).count (d.lengths.getD i default) := by
  rw [Profile.counts_eq h]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hi]
  rfl

theorem Profile.singleton_slot {d : Datum} {r : Profile} (valid : r.correct d=true)
    {j : Nat} (hj : j<d.sites.length) {v : Coeff}
    (hits : (d.sites.map (distance d r.point))[j]?=some v) (fresh : v∉d.lengths)
    (once : (d.sites.map (distance d r.point)).count v=1) :
    ∃ i,(i,j)∈r.singles ∧ d.missing[i]?=some v := by
  let row := d.sites.map (distance d r.point)
  let singles := (List.range row.length).filter fun t =>
    let z := row.getD t default
    !(d.lengths.contains z) && row.count z == 1
  have z : row.getD j default=v := by
    rw [List.getD_eq_getElem?_getD]
    change (d.sites.map (distance d r.point))[j]?.getD default=v
    rw [hits]
    rfl
  have hmem : j∈singles := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (by simpa [row] using hj),?_⟩
    simp [z,List.contains_iff_mem,fresh,row,once]
  obtain ⟨part,_⟩ := Bool.and_eq_true_iff.mp valid
  have slots := (Bool.and_eq_true_iff.mp part).2
  obtain ⟨t,ht,same⟩ := List.any_eq_true.mp (List.all_eq_true.mp slots j hmem)
  obtain ⟨jval,vval⟩ := Bool.and_eq_true_iff.mp same
  obtain ⟨i,k⟩ := t
  have kj : k=j := eq_of_beq jval
  have found : d.missing[i]?=row[j]? := eq_of_beq vval
  exact ⟨i,kj ▸ ht,found.trans hits⟩

theorem unique_slot {α : Type} (xs : List α) (nodup : xs.Nodup) {v : α} {i j : Nat}
    (left : xs[i]?=some v) (right : xs[j]?=some v) : i=j := by
  induction xs generalizing i j with
  | nil => simp at left
  | cons x xs ih =>
    obtain ⟨absent,nd⟩ := List.nodup_cons.mp nodup
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        have xv : x=v := Option.some.inj left
        exact (absent (xv.symm ▸ List.mem_of_getElem? right)).elim
    | succ i =>
      cases j with
      | zero =>
        have xv : x=v := Option.some.inj right
        exact (absent (xv.symm ▸ List.mem_of_getElem? left)).elim
      | succ j => exact congrArg Nat.succ (ih nd left right)

end Erdos132.IntegralAnchor
#print axioms Erdos132.IntegralAnchor.Profile.old_count
#print axioms Erdos132.IntegralAnchor.Profile.singleton_slot
#print axioms Erdos132.IntegralAnchor.unique_slot
