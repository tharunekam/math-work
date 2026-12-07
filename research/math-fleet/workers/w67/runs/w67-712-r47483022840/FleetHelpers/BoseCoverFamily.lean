import FleetHelpers.BoseCoverAdjoin

namespace FleetHelpers.BoseCoverFamily

open Finset FleetHelpers.BoseCoverAdjoin

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

def move (e : X ≃ Y) (B : Finset (Finset X)) : Finset (Finset Y) :=
  B.image fun p => p.map e.toEmbedding

theorem move_count (e : X ≃ Y) (B : Finset (Finset X)) : (move e B).card≤B.card :=
  Finset.card_image_le

theorem move_uniform (e : X ≃ Y) (B : Finset (Finset X)) (hu : ∀ p∈B,p.card=3)
    (b : Finset Y) (hb : b∈move e B) : b.card=3 := by
  obtain ⟨p,h,rfl⟩ := Finset.mem_image.mp hb
  simpa using hu p h

theorem move_cover (e : X ≃ Y) (B : Finset (Finset X))
    (cover : ∀ x y : X,x≠y → ∃ p∈B,x∈p ∧ y∈p) (x y : Y) (ne : x≠y) :
    ∃ b∈move e B,x∈b ∧ y∈b := by
  obtain ⟨p,m,a,b⟩ := cover (e.symm x) (e.symm y) (fun eq => ne (e.symm.injective eq))
  exact ⟨p.map e.toEmbedding,Finset.mem_image.mpr ⟨p,m,rfl⟩,
      Finset.mem_map.mpr ⟨_,a,e.apply_symm_apply _⟩,
      Finset.mem_map.mpr ⟨_,b,e.apply_symm_apply _⟩⟩

/-- An explicit optimal-size covering of all pairs by triples on 6t+4 points. -/
theorem exists_cover (t : ℕ) :
    ∃ B : Finset (Finset (Fin (6*t+4))), (∀ b∈B,b.card=3) ∧
      (∀ x y : Fin (6*t+4),x≠y → ∃ b∈B,x∈b ∧ y∈b) ∧
      6*B.card≤(6*t+4)^2+2 := by
  classical
  let A := ZMod (2*t+1)
  let half : A → A := fun z => ((t+1 : ℕ) : A)*z
  let B := BoseTripleCover.blocks half
  let h := 3*t+1
  let e : (A × ZMod 3) ≃ Fin (2*h+1) := Fintype.equivFinOfCardEq (by
    simp [A,h,Fintype.card_prod,ZMod.card]
    <;> omega)
  let B' := move e B
  let T := adjoin B' (pairs h)
  let g : Option (Fin (2*h+1)) ≃ Fin (6*t+4) := Fintype.equivFinOfCardEq (by
    simp [h]
    <;> omega)
  have uB : ∀ p∈B,p.card=3 := BoseTripleCover.uniform half
  have cB : ∀ x y : A × ZMod 3,x≠y → ∃ b∈B,x∈b ∧ y∈b :=
    fun x y _ => BoseTripleCover.covers half (BoseTripleCover.odd_half t) x y
  have uT : ∀ p∈T,p.card=3 := adjoin_uniform _ _ (move_uniform e B uB)
    (pairs_uniform h (by dsimp [h]; omega))
  have cT : ∀ x y : Option (Fin (2*h+1)),x≠y → ∃ b∈T,x∈b ∧ y∈b :=
    adjoin_covers _ _ (move_cover e B cB) (pairs_cover h)
  refine ⟨move g T,move_uniform g T uT,move_cover g T cT,?_⟩
  have bound : B.card ≤ (2*t+1)+(2*t+1).choose 2*3 := by
    simpa [B,A,ZMod.card] using BoseTripleCover.count half
  have edge := move_count e B
  have add := adjoin_count B' (pairs h)
  have ps := pairs_count h
  have out := move_count g T
  change T.card≤B'.card+(pairs h).card at add
  change B'.card≤B.card at edge
  dsimp [h] at ps
  have choose : (2*t+1).choose 2*2=(2*t+1)*(2*t) := by
    simpa using (Nat.choose_mul (n:=2*t+1) (k:=2) (s:=1) (by decide))
  nlinarith only [bound,edge,add,ps,out,choose]

end FleetHelpers.BoseCoverFamily
