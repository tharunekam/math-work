import PhysicalPinDrawing

namespace Erdos132.DirectSixNormalization

open Finset
open Erdos132.PlanarGram (Plane sqDist)

private def firstFour (i : Fin 4) : Fin 6 := ⟨i.val,by omega⟩
private theorem firstFour_inj : Function.Injective firstFour := by decide

/-- Every measured six-site set gets an actual normalized six-site drawing by
first normalizing four sites and then successively adjoining the remaining two.
Each normalized drawing still covers precisely the original old sites. -/
theorem six_points (c4 c5 c6 : Catalogue) (four : Normal c4 4 0)
    (five : ∀i<c4.positiveCount,Normal c5 5 (c4.positiveWord i))
    (six : ∀i<c5.positiveCount,Normal c6 6 (c5.positiveWord i))
    (B : Finset Plane) (size : B.card=6) (value : Fin 4 → ℝ)
    (unique : Function.Injective value) (nonzero : ∀c,value c≠0)
    (levels : ∀x∈B,∀y∈B,x≠y → ∃c,sqDist x y=value c) :
    ∃i<c6.positiveCount,Nonempty (Drawing 6 B value (c6.positiveWord i)) := by
  classical
  let e : ↥B ≃ Fin 6:=Finset.equivFinOfCardEq size
  let p : Fin 6 ↪ Plane:=⟨fun i=>(e.symm i).val,Subtype.val_injective.comp e.symm.injective⟩
  let old : Fin 4 ↪ Plane:=⟨fun i=>p (firstFour i),p.injective.comp firstFour_inj⟩
  let S:=univ.map old
  have allS (x : Plane) : x∈S ↔ ∃i,old i=x := by
    constructor
    · intro hx
      obtain ⟨i,_,eq⟩:=mem_map.mp hx
      exact ⟨i,eq⟩
    · rintro ⟨i,rfl⟩
      exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have inside (i : Fin 6) : p i∈B := (e.symm i).property
  have sub : S⊆B := by
    intro x hx
    obtain ⟨i,rfl⟩:=(allS x).mp hx
    exact inside (firstFour i)
  have dis (j : Fin 6) (large : 4≤j.val) : p j∉S := by
    intro mem
    obtain ⟨i,eq⟩:=(allS _).mp mem
    have same : firstFour i=j := p.injective eq
    have nums : i.val=j.val := congrArg Fin.val same
    omega
  have each (i j : Fin 4) : ∃c : Fin 4,i<j → sqDist (old i) (old j)=value c := by
    by_cases lt : i<j
    · obtain ⟨c,hit⟩:=levels (old i) (inside (firstFour i)) (old j) (inside (firstFour j)) (old.injective.ne (ne_of_lt lt))
      exact ⟨c,fun _=>hit⟩
    · exact ⟨0,fun h=>False.elim (lt h)⟩
  choose f hf using each
  obtain ⟨a,ha,⟨d4⟩⟩:=four_points four old allS value unique nonzero f hf
  have new4 : p 4∉S := dis 4 (by decide)
  have available (i : Fin 4) : ∃c,sqDist (d4.site i) (p 4)=value c := by
    have mem:=(d4.enumerates _).mpr ⟨i,rfl⟩
    exact levels _ (sub mem) _ (inside 4) (fun eq=>new4 (eq ▸ mem))
  choose spoke4 h4 using available
  obtain ⟨b,hb,⟨d5⟩⟩:=add_point (Or.inl rfl) (five a ha) d4 unique nonzero (p 4) new4 spoke4 h4
  have new5 : p 5∉insert (p 4) S := by
    intro mem
    rcases mem_insert.mp mem with eq|hs
    · exact (by decide : (5 : Fin 6)≠4) (p.injective eq)
    · exact dis 5 (by decide) hs
  have sub5 : insert (p 4) S⊆B := insert_subset (inside 4) sub
  have available5 (i : Fin 5) : ∃c,sqDist (d5.site i) (p 5)=value c := by
    have mem:=(d5.enumerates _).mpr ⟨i,rfl⟩
    exact levels _ (sub5 mem) _ (inside 5) (fun eq=>new5 (eq ▸ mem))
  choose spoke5 h5 using available5
  have final:=add_point (Or.inr rfl) (six b hb) d5 unique nonzero (p 5) new5 spoke5 h5
  have rest : insert (p 5) (insert (p 4) S)=B := by
    apply eq_of_subset_of_card_le (insert_subset (inside 5) sub5)
    rw [card_insert_of_notMem new5,card_insert_of_notMem new4,size]
    change 6≤(univ.map old).card+1+1
    simp
  rw [rest] at final
  exact final

end Erdos132.DirectSixNormalization
#print axioms Erdos132.DirectSixNormalization.six_points
