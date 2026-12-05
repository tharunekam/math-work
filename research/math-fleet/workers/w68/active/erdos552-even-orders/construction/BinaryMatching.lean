import BinarySwitch

/-! The actual affine matching at one inserted label and its persistence
under all other label switches. -/

namespace W68BinaryMatching

open SimpleGraph W68AffineHost W68BinarySwitch

section Labels

variable {X F : Type*} [Field F] [CharP F 2] [DecidableEq X] [DecidableEq F]

def pointAt (col : X → F) (y : F) (x : X) : X × F := (x, col x + y)

theorem pointAt_injective (col : X → F) (y : F) : Function.Injective (pointAt col y) :=
  fun _ _ h => congrArg Prod.fst h

def endpoints (col : X → F) (A : Finset X) (y : F) : Finset (X × F) :=
  A.image (pointAt col y)

theorem endpoints_card (col : X → F) (A : Finset X) (y : F) :
    (endpoints col A y).card = A.card :=
  Finset.card_image_of_injective A (pointAt_injective col y)

theorem endpoints_disjoint (col : X → F) (A : Finset X) {y z : F} (hy : y ≠ z) :
    Disjoint (endpoints col A y) (endpoints col A z) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hp
  obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hq
  have he := hx.trans hu.symm
  have hxu : x = u := congrArg Prod.fst he
  subst u
  have hs : col x + y = col x + z := congrArg Prod.snd he
  exact hy (add_left_cancel hs)

/-- A column edge is lifted to its full affine perfect matching. The
old graph may contain additional edges, such as the internal factors at t=k. -/
def ContainsLift (G : SimpleGraph (X × F)) (H : SimpleGraph X) (col : X → F) : Prop :=
  ∀ a b : X × F, H.Adj a.1 b.1 → a.2 + b.2 = col a.1 * col b.1 → G.Adj a b

def affineMatching (G : SimpleGraph (X × F)) (H : SimpleGraph X) (col : X ↪ F)
    (A : Finset X) (mate : X → X)
    (hclosed : ∀ x ∈ A, mate x ∈ A) (hp : ∀ x ∈ A, col (mate x) = partner (col x))
    (hfresh : ∀ x ∈ A, col x ≠ 1) (hpair : ∀ x ∈ A, H.Adj x (mate x))
    (hlift : ContainsLift G H col) (y : F) : MatchingData G where
  endpoints := endpoints col A y
  mate := fun p => pointAt col y (mate p.1)
  closed p h := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨mate x, hclosed x hx, rfl⟩
  invol p h := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
    have hm : mate (mate x) = x := col.injective (by
      rw [hp (mate x) (hclosed x hx), hp x hx, partner_involutive (col x)])
    exact congrArg (pointAt col y) hm
  edge p h := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
    apply hlift _ _ (hpair x hx)
    change col x + y + (col (mate x) + y) = col x * col (mate x)
    rw [hp x hx]
    exact (switch_incidence (hfresh x hx) y).1

theorem affine_spoke (col : X → F) (A : Finset X) (y : F)
    (hcol : ∀ x ∈ A, col x ≠ 1) {p : X × F} (hp : p ∈ endpoints col A y) :
    (host F).Adj (.point 1 y) (.point (col p.1) p.2) := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
  refine ⟨?_, (switch_incidence (hcol x hx) y).2.1⟩
  intro he
  have h : (1 : F) = col x := (Vertex.point.inj he).1
  exact hcol x hx h.symm

end Labels

section Transport

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- A disjoint matching on old vertices survives the first augmentation. -/
def after (D E : MatchingData G) (hd : Disjoint D.endpoints E.endpoints) :
    MatchingData (augment D) where
  endpoints := E.endpoints.image some
  mate := Option.map E.mate
  closed p hp := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_image.mpr ⟨E.mate v, E.closed v hv, rfl⟩
  invol p hp := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
    exact congrArg some (E.invol v hv)
  edge p hp := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
    refine ⟨E.edge v hv, ?_⟩
    exact fun hD => False.elim (Finset.disjoint_left.mp hd hD hv)

theorem after_card (D E : MatchingData G) (hd : Disjoint D.endpoints E.endpoints) :
    (after D E hd).endpoints.card = E.endpoints.card :=
  Finset.card_image_of_injective E.endpoints (fun _ _ h => Option.some.inj h)

theorem after_disjoint (D E T : MatchingData G)
    (he : Disjoint D.endpoints E.endpoints) (ht : Disjoint D.endpoints T.endpoints)
    (het : Disjoint E.endpoints T.endpoints) :
    Disjoint (after D E he).endpoints (after D T ht).endpoints := by
  apply Finset.disjoint_left.mpr
  intro p hE hT
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hE
  obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp hT
  have hwv : w = v := Option.some.inj heq
  subst w
  exact Finset.disjoint_left.mp het hv hw

end Transport

#print axioms W68BinaryMatching.endpoints_card
#print axioms W68BinaryMatching.endpoints_disjoint
#print axioms W68BinaryMatching.affineMatching
#print axioms W68BinaryMatching.affine_spoke
#print axioms W68BinaryMatching.after
#print axioms W68BinaryMatching.after_card
#print axioms W68BinaryMatching.after_disjoint

end W68BinaryMatching
