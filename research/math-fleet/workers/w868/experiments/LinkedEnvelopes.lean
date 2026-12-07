import W868Draft.ConditionedPatchCover

set_option autoImplicit false
set_option warningAsError true

namespace W868.LinkedEnvelopes

open SimpleGraph

variable {P V J : Type*}

def envelope (A : P → SimpleGraph V) (C : Set P) : SimpleGraph V :=
  ⨆ p : C, A p.val

theorem mem_envelope (A : P → SimpleGraph V) (C : Set P) (x y : V) :
    (envelope A C).Adj x y ↔ ∃ p ∈ C, (A p).Adj x y := by
  simp [envelope, SimpleGraph.iSup_adj]

/-- If the graphs in a class jointly extend on finite subfamilies, a clique
in their union already occurs in a single extending graph. -/
theorem envelope_cliqueFree (A : P → SimpleGraph V) (C : Set P) (k : ℕ)
    (safe : ∀ p, (A p).CliqueFree k)
    (common : ∀ F : Finset P, (F : Set P) ⊆ C → ∃ q, ∀ p ∈ F, A p ≤ A q) :
    (envelope A C).CliqueFree k := by
  classical
  intro s clique
  let pairs := (s.product s).filter fun t => t.1 ≠ t.2
  have get (t : pairs) : ∃ p ∈ C, (A p).Adj t.val.1 t.val.2 := by
    have h := Finset.mem_filter.mp t.property
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp h.1
    exact (mem_envelope A C _ _).mp (clique.isClique hx hy h.2)
  choose p mem edge using get
  let F := Finset.univ.image p
  have subset : (F : Set P) ⊆ C := by
    intro a ha
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp ha
    exact mem t
  obtain ⟨q,extend⟩ := common F subset
  apply safe q s
  refine ⟨?_,clique.card_eq⟩
  intro x hx y hy ne
  let t : pairs := ⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,ne⟩⟩
  exact extend (p t) (Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩) (edge t)

/-- Only the classes used by the actual graph need to have a countable
enumeration. The full set of available classes may be arbitrarily large. -/
theorem witness_of_active_classes (G : SimpleGraph V) (A : P → SimpleGraph V)
    (classes : J → Set P) (active : ℕ → J)
    (safe : ∀ p, (A p).CliqueFree 4)
    (common : ∀ j (F : Finset P), (F : Set P) ⊆ classes j → ∃ q, ∀ p ∈ F, A p ≤ A q)
    (hit : ∀ x y, G.Adj x y → ∃ n, (envelope A (classes (active n))).Adj x y)
    (ramsey : ¬Erdos595.IsCountableUnionOfTriangleFree G) :
    ∃ j, (envelope A (classes j)).CliqueFree 4 ∧
      ¬Erdos595.IsCountableUnionOfTriangleFree (envelope A (classes j)) := by
  classical
  by_contra missing
  apply ramsey
  apply W868.FinitePatchLift.pullback_cover_family G (fun n => envelope A (classes (active n)))
    (fun _ => id) hit
  intro n
  apply Classical.byContradiction
  exact fun bad => missing ⟨active n,envelope_cliqueFree A _ 4 safe (common _),bad⟩

/-- A common class of pure decisions for a countable edge colouring supplies
a ground cover if decisions for finitely many edges can be combined. -/
theorem cover_of_pure_decisions (G : SimpleGraph V) (B : ℕ → P → SimpleGraph V) (C : Set P)
    (safe : ∀ n p, (B n p).CliqueFree 3)
    (common : ∀ n (F : Finset P), (F : Set P) ⊆ C → ∃ q, ∀ p ∈ F, B n p ≤ B n q)
    (decides : ∀ x y, G.Adj x y → ∃ n p, p ∈ C ∧ (B n p).Adj x y) :
    Erdos595.IsCountableUnionOfTriangleFree G := by
  apply W868.FinitePatchLift.pullback_cover_family G (fun n => envelope (B n) C) (fun _ => id)
  · intro x y edge
    obtain ⟨n,p,hp,h⟩ := decides x y edge
    exact ⟨n,(mem_envelope (B n) C x y).mpr ⟨p,hp,h⟩⟩
  · intro n
    refine ⟨fun _ => envelope (B n) C,fun _ => envelope_cliqueFree (B n) C 3 (safe n) (common n),?_⟩
    simp

end W868.LinkedEnvelopes

#print axioms W868.LinkedEnvelopes.mem_envelope
#print axioms W868.LinkedEnvelopes.envelope_cliqueFree
#print axioms W868.LinkedEnvelopes.witness_of_active_classes
#print axioms W868.LinkedEnvelopes.cover_of_pure_decisions
