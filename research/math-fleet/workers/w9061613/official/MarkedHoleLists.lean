import LooseHoleLists
import MarkedRegions
namespace PentominoPhysicalZones
open OMA.S_oeis_a214294
open PentominoPhysical PentominoShallowDiagonal PentominoHoleExclusions
open PentominoNineHoles (locate)

theorem point_in_corner_list {n : Nat} (large : 30≤n) {L : Bool→Bool→List Cell}
    (small : ∀ s t,∀ p∈L s t,p.1<15 ∧ p.2<15) {p : Cell} (mem : p∈cornerList n L) :
    ∃ s t,locate n p=cornerZone s t := by
  simp only [cornerList,List.mem_append,List.mem_map] at mem
  rcases mem with ⟨q,h,rfl⟩|⟨q,h,rfl⟩|⟨q,h,rfl⟩|⟨q,h,rfl⟩
  · exact ⟨false,false,local_zone large false false (small _ _ q h).1 (small _ _ q h).2⟩
  · exact ⟨false,true,local_zone large false true (small _ _ q h).1 (small _ _ q h).2⟩
  · exact ⟨true,false,local_zone large true false (small _ _ q h).1 (small _ _ q h).2⟩
  · exact ⟨true,true,local_zone large true true (small _ _ q h).1 (small _ _ q h).2⟩

theorem outside_list {n : Nat} (large : 30≤n) {L : Bool→Bool→List Cell}
    (small : ∀ s t,∀ p∈L s t,p.1<15 ∧ p.2<15) {p : Cell} (s : Bool)
    (side : locate n p=sideStrip s ∨ locate n p=topStrip s) : p∉cornerList n L := by
  intro h
  obtain ⟨a,b,z⟩ := point_in_corner_list large small h
  rcases side with e|e <;> rw [e] at z <;> cases a <;> cases b <;> cases s <;> contradiction

theorem extend_marked {F : Finset Cell} {L : List Cell} {p : Cell} (clean : L.Nodup) (sub : L.toFinset⊆F)
    (inside : p∈F) (outside : p∉L) : (p::L).Nodup ∧ (p::L).toFinset⊆F := by
  refine ⟨List.nodup_cons.mpr ⟨outside,clean⟩,?_⟩
  intro x hx
  have mem : x=p ∨ x∈L := by simpa using hx
  rcases mem with rfl|h
  · exact inside
  · exact sub (by simpa using h)

theorem full_if_counted {F : Finset Cell} {L : List Cell} (clean : L.Nodup) (sub : L.toFinset⊆F)
    (length : F.card=L.length) : L.toFinset=F := by
  apply Finset.eq_of_subset_of_card_le sub
  rw [length,List.card_toFinset,clean.dedup]

theorem near_square {n : Nat} (large : 60≤n) {F : Finset (Finset Cell)} {p : Cell}
    (far : 22≤p.1 ∨ 22≤p.2) {L : Bool→Bool→List Cell} (small : ∀ s t,∀ u∈L s t,u.1<15 ∧ u.2<15)
    (entire : (p::cornerList n L).toFinset=BoardHoles n F)
    (x : Nat) (hx : x<22) (y : Nat) (hy : y<22) :
    defect (n:=n) F (x,y) ↔ (x,y)∈L false false := by
  change (x,y)∈BoardHoles n F ↔ _
  rw [←entire]
  simp only [List.mem_toFinset,List.mem_cons,cornerList,List.mem_append,List.mem_map]
  constructor
  · rintro (eq|⟨u,h,e⟩|⟨u,h,e⟩|⟨u,h,e⟩|⟨u,h,e⟩)
    · subst p
      rcases far with h|h <;> omega
    · have eq : u=(x,y) := by simpa [frame,coordinate] using e
      simpa only [eq] using h
    · have b := (small false true u h).2
      have v := congrArg Prod.snd e
      change coordinate n true u.2=y at v
      simp [coordinate,show u.2<n by omega] at v
      omega
    · have b := (small true false u h).1
      have v := congrArg Prod.fst e
      change coordinate n true u.1=x at v
      simp [coordinate,show u.1<n by omega] at v
      omega
    · have b := (small true true u h).1
      have v := congrArg Prod.fst e
      change coordinate n true u.1=x at v
      simp [coordinate,show u.1<n by omega] at v
      omega
  · intro h
    exact Or.inr (Or.inl ⟨(x,y),h,rfl⟩)

end PentominoPhysicalZones
#print axioms PentominoPhysicalZones.near_square
#print axioms PentominoPhysicalZones.full_if_counted
