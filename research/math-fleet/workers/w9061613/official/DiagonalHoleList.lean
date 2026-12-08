import ProjectedCornerEdges
namespace PentominoPhysicalZones
open OMA.S_oeis_a214294
open PentominoHoleExclusions PentominoPhysical PentominoShallowDiagonal
open PentominoNineHoles (Zone locate)

def physicalFour (n a b c t : Nat) :=
  (triple a).map (frame n false false) ++ (pair b).map (frame n false true) ++
  (pair c).map (frame n true false) ++ (triple t).map (frame n true true)

private theorem append_clean {α : Type} {A B : List α} (na : A.Nodup) (nb : B.Nodup)
    (apart : ∀ p∈A, p∈B → False) : (A++B).Nodup := by
  induction A with
  | nil => simpa using nb
  | cons p A ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp na
    apply List.nodup_cons.mpr
    constructor
    · intro h
      rcases List.mem_append.mp h with ha|hb
      · exact out ha
      · exact apart p (by simp) hb
    · exact ih tail (fun x hx => apart x (by simp [hx]))

private theorem four_clean {n : Nat} {A B C D : List Cell}
    (a : A.Nodup) (b : B.Nodup) (c : C.Nodup) (d : D.Nodup)
    (za : ∀ p∈A, locate n p=.nw) (zb : ∀ p∈B, locate n p=.ne)
    (zc : ∀ p∈C, locate n p=.sw) (zd : ∀ p∈D, locate n p=.se) :
    (A++B++C++D).Nodup := by
  apply append_clean a
  · apply append_clean b
    · apply append_clean c d
      intro p h k
      have u := zc p h
      have v := zd p k
      simp_all
    · intro p h k
      have u := zb p h
      rcases List.mem_append.mp k with u₁|u₂
      · have v := zc p u₁; simp_all
      · have v := zd p u₂; simp_all
  · intro p h k
    have u := za p h
    rcases List.mem_append.mp k with u₁|more
    · have v := zb p u₁; simp_all
    · rcases List.mem_append.mp more with u₂|u₃
      · have v := zc p u₂; simp_all
      · have v := zd p u₃; simp_all

theorem exact_four {n a b c t : Nat} (large : 30≤n) {F : Finset (Finset Cell)}
    (total : (BoardHoles n F).card=10) (av : a<576) (bv : b<4) (cv : c<4) (tv : t<576)
    (holeA : ∀ p∈triple a, defect (n:=n) F (frame n false false p))
    (holeB : ∀ p∈pair b, defect (n:=n) F (frame n false true p))
    (holeC : ∀ p∈pair c, defect (n:=n) F (frame n true false p))
    (holeD : ∀ p∈triple t, defect (n:=n) F (frame n true true p)) :
    (physicalFour n a b c t).Nodup ∧ (physicalFour n a b c t).toFinset=BoardHoles n F := by
  classical
  obtain ⟨ua,la,ba⟩ := point_bounds.1 ⟨a,av⟩
  obtain ⟨ub,lb,bb⟩ := point_bounds.2 ⟨b,bv⟩
  obtain ⟨uc,lc,bc⟩ := point_bounds.2 ⟨c,cv⟩
  obtain ⟨ud,ld,bd⟩ := point_bounds.1 ⟨t,tv⟩
  have zone (s t : Bool) (L : List Cell) (small : ∀ p∈L,p.1<15 ∧ p.2<15) :
      ∀ q∈L.map (frame n s t), locate n q=cornerZone s t := by
    intro q mem
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
    exact local_zone large s t (small p hp).1 (small p hp).2
  have unique : (physicalFour n a b c t).Nodup := four_clean
    (List.Nodup.map (frame_inv n false false).injective ua)
    (List.Nodup.map (frame_inv n false true).injective ub)
    (List.Nodup.map (frame_inv n true false).injective uc)
    (List.Nodup.map (frame_inv n true true).injective ud)
    (zone false false _ ba) (zone false true _ bb) (zone true false _ bc) (zone true true _ bd)
  refine ⟨unique,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro p hp
    have mem : p∈physicalFour n a b c t := by simpa using hp
    simp only [physicalFour,List.mem_append,List.mem_map] at mem
    rcases mem with ⟨q,hq,rfl⟩|⟨q,hq,rfl⟩|⟨q,hq,rfl⟩|⟨q,hq,rfl⟩
    · exact holeA q hq
    · exact holeB q hq
    · exact holeC q hq
    · exact holeD q hq
  · rw [total,List.card_toFinset,unique.dedup]
    simp [physicalFour,la,lb,lc,ld]

def pointResidues (p : Cell) : Cell := (p.1%6,p.2%6)

theorem reduced_frame {n : Nat} (s t : Bool) (p : Cell) (x : p.1<n) (y : p.2<n) :
    pointResidues (frame n s t p)=actual (n%6) s t p := by
  have axis (v : Nat) (b : Bool) (h : v<n) : coordinate n b v%6=residue (n%6) b v := by
    cases b
    · simp [coordinate,residue]
    · simpa [coordinate,h] using reflected_residue h
  exact Prod.ext (axis p.1 s x) (axis p.2 t y)

private theorem map_on {α β : Type} {f g : α→β} {L : List α} (same : ∀ p∈L, f p=g p) :
    L.map f=L.map g := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [List.map_cons]
    rw [same p (by simp),ih (fun q h => same q (by simp [h]))]

theorem reduce_four {n a b c t : Nat} (large : 30≤n)
    (av : a<576) (bv : b<4) (cv : c<4) (tv : t<576) :
    (physicalFour n a b c t).map pointResidues=four (n%6) a b c t := by
  have part (s t : Bool) (L : List Cell) (small : ∀ p∈L,p.1<15 ∧ p.2<15) :
      (L.map (frame n s t)).map pointResidues=L.map (actual (n%6) s t) := by
    rw [List.map_map]
    apply map_on
    intro p hp
    have bounds := small p hp
    exact reduced_frame s t p (by omega) (by omega)
  simp only [physicalFour,four,List.map_append,
    part false false _ (point_bounds.1 ⟨a,av⟩).2.2,
    part false true _ (point_bounds.2 ⟨b,bv⟩).2.2,
    part true false _ (point_bounds.2 ⟨c,cv⟩).2.2,
    part true true _ (point_bounds.1 ⟨t,tv⟩).2.2]

end PentominoPhysicalZones
#print axioms PentominoPhysicalZones.exact_four
#print axioms PentominoPhysicalZones.reduce_four
