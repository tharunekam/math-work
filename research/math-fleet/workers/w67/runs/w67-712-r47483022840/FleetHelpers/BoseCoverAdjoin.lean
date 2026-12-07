import FleetHelpers.BoseTripleCover

namespace FleetHelpers.BoseCoverAdjoin

open Finset

private def evenPoint (h : ℕ) (j : Fin h) : Fin (2*h+1) := ⟨2*j.val,by omega⟩
private def oddPoint (h : ℕ) (j : Fin h) : Fin (2*h+1) := ⟨2*j.val+1,by omega⟩

/-- Cover an odd ground set by pairs. Point zero occurs twice. -/
def pairs (h : ℕ) : Finset (Finset (Fin (2*h+1))) :=
  insert {0,Fin.last (2*h)}
    ((univ : Finset (Fin h)).image fun j => {evenPoint h j,oddPoint h j})

theorem pairs_count (h : ℕ) : (pairs h).card≤h+1 := by
  have ih := Finset.card_image_le (s := (univ : Finset (Fin h)))
    (f := fun j => ({evenPoint h j,oddPoint h j} : Finset (Fin (2*h+1))))
  have ins := Finset.card_insert_le (s := (univ : Finset (Fin h)).image
    (fun j => ({evenPoint h j,oddPoint h j} : Finset (Fin (2*h+1)))))
    ({0,Fin.last (2*h)} : Finset (Fin (2*h+1)))
  simpa [pairs] using ins.trans (Nat.add_le_add_right (by simpa using ih) 1)

theorem pairs_uniform (h : ℕ) (ph : 0<h) (p : Finset (Fin (2*h+1))) (mem : p∈pairs h) : p.card=2 := by
  rcases Finset.mem_insert.mp mem with eq|old
  · subst p
    have ne : (0 : Fin (2*h+1)) ≠ Fin.last (2*h) := by
      intro eq
      have z := congrArg Fin.val eq
      simp at z
      omega
    simp [ne]
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp old
    have ne : evenPoint h j ≠ oddPoint h j := by
      intro eq
      have z := congrArg Fin.val eq
      simp [evenPoint,oddPoint] at z
    simp [ne]

theorem pairs_cover (h : ℕ) (x : Fin (2*h+1)) : ∃ p∈pairs h,x∈p := by
  by_cases last : x.val=2*h
  · have eq : x=Fin.last (2*h) := Fin.ext last
    exact ⟨_,Finset.mem_insert_self _ _,by simp [eq]⟩
  · let j : Fin h := ⟨x.val/2,by have := x.isLt; omega⟩
    refine ⟨{evenPoint h j,oddPoint h j},Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩),?_⟩
    by_cases par : x.val%2=0
    · have eq : x=evenPoint h j := Fin.ext (by dsimp [evenPoint,j]; omega)
      simp [eq]
    · have eq : x=oddPoint h j := Fin.ext (by dsimp [oddPoint,j]; omega)
      simp [eq]

variable {V : Type*} [DecidableEq V]
def oldPoint : V ↪ Option V := ⟨some,fun _ _ h => Option.some.inj h⟩

def adjoin (B P : Finset (Finset V)) : Finset (Finset (Option V)) :=
  (B.image fun b => b.map oldPoint) ∪ (P.image fun p => insert none (p.map oldPoint))

theorem adjoin_count (B P : Finset (Finset V)) : (adjoin B P).card≤B.card+P.card := by
  unfold adjoin
  exact Finset.card_union_le.trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)

theorem adjoin_uniform (B P : Finset (Finset V)) (hb : ∀ b∈B,b.card=3)
    (hp : ∀ p∈P,p.card=2) (T : Finset (Option V)) (mem : T∈adjoin B P) : T.card=3 := by
  rcases Finset.mem_union.mp mem with oldmem|newmem
  · obtain ⟨b,m,rfl⟩ := Finset.mem_image.mp oldmem
    simpa using hb b m
  · obtain ⟨p,m,rfl⟩ := Finset.mem_image.mp newmem
    have miss : none∉p.map oldPoint := by
      intro h
      obtain ⟨j,_,eq⟩ := Finset.mem_map.mp h
      exact Option.noConfusion (show some j=none from eq)
    rw [Finset.card_insert_of_notMem miss,Finset.card_map,hp p m]

theorem adjoin_covers (B P : Finset (Finset V))
    (hb : ∀ x y : V,x≠y → ∃ b∈B,x∈b ∧ y∈b)
    (hp : ∀ x : V,∃ p∈P,x∈p) (x y : Option V) (ne : x≠y) :
    ∃ b∈adjoin B P,x∈b ∧ y∈b := by
  have fresh (x : V) : ∃ b∈adjoin B P,none∈b ∧ some x∈b := by
    obtain ⟨p,mem,point⟩ := hp x
    exact ⟨_,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p,mem,rfl⟩),
      Finset.mem_insert_self _ _,Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨x,point,rfl⟩)⟩
  cases x with
  | none =>
    cases y with
    | none => exact (ne rfl).elim
    | some b => exact fresh b
  | some a =>
    cases y with
    | none =>
      obtain ⟨p,mem,left,right⟩ := fresh a
      exact ⟨p,mem,right,left⟩
    | some b =>
      obtain ⟨p,mem,left,right⟩ := hb a b (fun eq => ne (congrArg some eq))
      exact ⟨_,Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p,mem,rfl⟩),
        Finset.mem_map.mpr ⟨a,left,rfl⟩,Finset.mem_map.mpr ⟨b,right,rfl⟩⟩

end FleetHelpers.BoseCoverAdjoin
