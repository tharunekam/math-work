import FleetHelpers.RegistrationBasis
import Mathlib.Data.List.Nodup

namespace FleetHelpers.TripleDictionary

open FleetHelpers.MaskFamilies FleetHelpers.LinkGeometry FleetHelpers.RegisteredLinks

private theorem sorted_word (n : Nat) {t : List Nat} (h : t ∈ triples n) :
    ∃ a b c : Nat, a < b ∧ b < c ∧ c < n ∧ t = [a,b,c] := by
  obtain ⟨a,_,ab⟩ := List.mem_flatMap.mp h
  obtain ⟨b,hb,bc⟩ := List.mem_flatMap.mp ab
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp bc
  exact ⟨a,b,c,of_decide_eq_true (List.mem_filter.mp hb).2,
    of_decide_eq_true (List.mem_filter.mp hc).2,List.mem_range.mp (List.mem_filter.mp hc).1,rfl⟩

private theorem nodup_words (n : Nat) : (triples n).Nodup := by
  unfold triples
  apply List.nodup_flatMap.mpr
  constructor
  · intro a _
    apply List.nodup_flatMap.mpr
    constructor
    · intro b _
      apply List.Nodup.map _ (List.nodup_range.filter _)
      intro i j h
      simpa using h
    · apply (List.nodup_range.filter _).imp
      intro i j hij t ti tj
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ti
      obtain ⟨_,_,eq⟩ := List.mem_map.mp tj
      exact hij (List.cons.inj (List.cons.inj eq).2).1.symm
  · apply List.nodup_range.imp
    intro i j hij t ti tj
    obtain ⟨_,_,xi⟩ := List.mem_flatMap.mp ti
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp xi
    obtain ⟨_,_,xj⟩ := List.mem_flatMap.mp tj
    obtain ⟨_,_,eq⟩ := List.mem_map.mp xj
    exact hij (List.cons.inj eq).1.symm

/-- The lexicographic triple dictionary has no duplicate registered finite edges. -/
theorem triple_rows_nodup (n : Nat) : (tripleRows n).Nodup := by
  apply List.Nodup.map_on _ (nodup_words n)
  intro p hp q hq same
  obtain ⟨a,b,c,ab,bc,cn,rfl⟩ := sorted_word n hp
  obtain ⟨x,y,z,xy,yz,zn,rfl⟩ := sorted_word n hq
  have mem (i : Nat) (hi : i < n) :
      (i = a ∨ i = b ∨ i = c) ↔ (i = x ∨ i = y ∨ i = z) := by
    have h := Finset.ext_iff.mp same (⟨i,hi⟩ : Fin n)
    simpa [asEdge] using h
  have ha := (mem a (by omega)).mp (Or.inl rfl)
  have hx := (mem x (by omega)).mpr (Or.inl rfl)
  have hc := (mem c cn).mp (Or.inr (Or.inr rfl))
  have hz := (mem z zn).mpr (Or.inr (Or.inr rfl))
  have hb := (mem b (by omega)).mp (Or.inr (Or.inl rfl))
  have first : a = x := by omega
  have last : c = z := by omega
  have middle : b = y := by omega
  rw [first,middle,last]

#print axioms triple_rows_nodup
end FleetHelpers.TripleDictionary
