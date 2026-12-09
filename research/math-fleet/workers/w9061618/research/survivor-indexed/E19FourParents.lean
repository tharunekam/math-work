import E19SmallTail
import E19RegisteredFresh

namespace E19FourParents
open E19CensusOrder E19RegisteredFresh E19TripleParents E19SmallTail E19MatchingPatterns

def Certified (rows : List Nat) : Prop :=
  ∃ model code, E19Unordered.Equivalent 12 rows model ∧ E19Packed.good 12 (model,code)=true

def Six : Prop := ∀ p, Geometry p → p.length=6 → Certified p
def Eight : Prop := ∀ p, Geometry p → p.length=8 → Triples p → Certified p
def Nine : Prop := ∀ p, Geometry p → p.length=9 → Triples p → hasThree p=false → Certified p
def Crossed : Prop := ∀ q rest, Geometry (q::rest) → rest.length=6 → card q=4 →
  Triples rest → crossedQuads (q::rest) → Certified (q::rest)

private theorem one (m : Nat) : Matching [m] := by
  intro a ha b hb ne
  simp only [List.mem_singleton] at ha hb
  exact False.elim (ne (ha.trans hb.symm))

private theorem restore {rows old future : List Nat} (p : rows.Perm (future++old))
    (matchRows : Matching future) (color : Certified old) : Restorable rows := by
  obtain ⟨model,code,iso,good⟩ := color
  exact E19RegisteredFresh.parent p matchRows iso good

theorem all_rows (six : Six) (eight : Eight) (nine : Nine) (crossed : Crossed) :
    ∀ rows, Geometry rows → Restorable rows := by
  apply E19RegisteredFresh.six_through_eleven
  intro rows geo lower upper
  by_cases early : rows.length=6
  · exact restore (future:=[]) (old:=rows) (.refl _) (by simp [Matching]) (six rows geo early)
  by_cases middle : rows.length=7 ∨ rows.length=8
  · obtain ⟨future,old,perm,rank,_,_,matching⟩ := E19NineParent.decompose_six geo middle
    exact restore perm matching (six old (geoSuffix (future:=future) (geo.perm perm)) rank)
  by_cases regular : rows.length=9
  · obtain ⟨s,perm,leg⟩ := arrange geo
    cases s with
    | nil => have n:=perm.length_eq;simp at n;omega
    | cons m old =>
      have n:=perm.length_eq
      have oldSize : old.length=8 := by simp only [List.length_cons] at n;omega
      have trip:=E19TripleParents.tail leg (by rw [←perm.length_eq,regular])
      exact restore (future:=[m]) perm (one m)
        (eight old (geoSuffix (future:=[m]) (geo.perm perm)) oldSize trip)
  have last : rows.length=10 ∨ rows.length=11 := by omega
  obtain ⟨future,old,perm,matching,outcome⟩:=E19SmallTail.split geo last
  have previous:=geoSuffix (future:=future) (geo.perm perm)
  apply restore perm matching
  rcases outcome with ⟨size,shape⟩ | ⟨size,shape,missing⟩ | ⟨q,r,rfl,size,four,t,meet⟩
  · exact eight old previous size shape
  · exact nine old previous size shape missing
  · exact crossed q r previous size four t meet

theorem registered (six : Six) (eight : Eight) (nine : Nine) (crossed : Crossed) :
    E19RegisteredPalette.H3 := E19RegisteredFresh.exact_H3 (all_rows six eight nine crossed)
end E19FourParents
#print axioms E19FourParents.registered
