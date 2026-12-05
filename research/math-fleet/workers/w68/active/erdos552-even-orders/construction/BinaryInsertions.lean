import BinaryMatching

/-! Insert any finite family of mutually disjoint certified affine switches,
retaining exact degree and producing a graph on the required `Fin` type. -/

namespace W68BinaryInsertions

open SimpleGraph W68AffineHost W68BinarySwitch W68BinaryMatching

universe u v

variable {F : Type v} [Field F] {V : Type u} {G : SimpleGraph V}

structure Pending (G : SimpleGraph V) (e : V ↪ Vertex F) where
  matching : MatchingData G
  point : Vertex F
  fresh : ∀ w, point ≠ e w
  spokes : ∀ w ∈ matching.endpoints, (host F).Adj point (e w)

def Compatible {e : V ↪ Vertex F} (a b : Pending G e) : Prop :=
  Disjoint a.matching.endpoints b.matching.endpoints ∧ a.point ≠ b.point

def extend {e : V ↪ Vertex F} (a : Pending G e) : Option V ↪ Vertex F where
  toFun
    | none => a.point
    | some w => e w
  inj' := by
    intro s t h
    cases s with
    | none =>
      cases t with
      | none => rfl
      | some w => exact False.elim (a.fresh w h)
    | some w =>
      cases t with
      | none => exact False.elim (a.fresh w h.symm)
      | some z => exact congrArg some (e.injective h)

theorem extend_edges {e : V ↪ Vertex F} (a : Pending G e)
    (oldEdges : ∀ {w z}, G.Adj w z → (host F).Adj (e w) (e z)) :
    ∀ {w z}, (augment a.matching).Adj w z → (host F).Adj (extend a w) (extend a z) := by
  intro w z h
  cases w with
  | none =>
    cases z with
    | none => exact False.elim h
    | some t => exact a.spokes t h
  | some s =>
    cases z with
    | none => exact (a.spokes s h).symm
    | some t => exact oldEdges h.1

def transport [DecidableEq V] {e : V ↪ Vertex F} (a b : Pending G e)
    (h : Compatible a b) : Pending (augment a.matching) (extend a) where
  matching := after a.matching b.matching h.1
  point := b.point
  fresh w := by
    cases w with
    | none => exact h.2.symm
    | some w => exact b.fresh w
  spokes w hw := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hw
    exact b.spokes t ht

theorem transport_compatible [DecidableEq V] {e : V ↪ Vertex F} (a b c : Pending G e)
    (hab : Compatible a b) (hac : Compatible a c) (hbc : Compatible b c) :
    Compatible (transport a b hab) (transport a c hac) :=
  ⟨after_disjoint _ _ _ hab.1 hac.1 hbc.1, hbc.2⟩

/-- Exact order, regularity and the non-induced obstruction used in H2. -/
def Realized (n k : ℕ) : Prop :=
  ∃ H : SimpleGraph (Fin n),
    (∀ [DecidableRel H.Adj] (w : Fin n), H.degree w = k) ∧ ¬ (cycleGraph 4).IsContained H

private theorem at_card [Fintype V] [DecidableRel G.Adj] (e : V ↪ Vertex F)
    (oldEdges : ∀ {w z}, G.Adj w z → (host F).Adj (e w) (e z)) {k : ℕ}
    (regular : ∀ w, G.degree w = k) : Realized (Fintype.card V) k := by
  classical
  let H := G.overFin (n := Fintype.card V) rfl
  let iso : G ≃g H := G.overFinIso rfl
  refine ⟨H, ?_, ?_⟩
  · intro _ w
    obtain ⟨z, rfl⟩ := iso.surjective w
    exact (iso.degree_eq z).trans (regular z)
  · apply c4_free_of_map H (iso.symm.toEquiv.toEmbedding.trans e)
    intro w z h
    exact oldEdges (iso.symm.map_rel_iff.mpr h)

theorem repeated_insertions (n k : ℕ) :
    ∀ {W : Type u} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (e : W ↪ Vertex F)
      (oldEdges : ∀ {w z}, H.Adj w z → (host F).Adj (e w) (e z))
      (regular : ∀ w, H.degree w = k)
      (P : Fin n → Pending H e)
      (size : ∀ i, (P i).matching.endpoints.card = k)
      (pairs : ∀ i j, i ≠ j → Compatible (P i) (P j)),
      Realized (Fintype.card W + n) k := by
  induction n with
  | zero =>
    intro W _ _ H _ e oldEdges regular _ _ _
    simpa using at_card e oldEdges regular
  | succ n ih =>
    intro W _ _ H _ e oldEdges regular P size pairs
    have hfirst (i : Fin n) : (0 : Fin (n + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
    let tail (i : Fin n) := transport (P 0) (P i.succ) (pairs 0 i.succ (hfirst i))
    have hs (i : Fin n) : (tail i).matching.endpoints.card = k :=
      (after_card _ _ (pairs 0 i.succ (hfirst i)).1).trans (size i.succ)
    have hp (i j : Fin n) (hne : i ≠ j) : Compatible (tail i) (tail j) := by
      apply transport_compatible
      apply pairs
      intro h
      apply hne
      apply Fin.ext
      exact Nat.succ.inj (congrArg Fin.val h)
    have result := ih (augment (P 0).matching) (extend (P 0))
      (extend_edges (P 0) oldEdges) (augment_regular (P 0).matching regular (size 0))
      tail hs hp
    have hc : Fintype.card (Option W) + n = Fintype.card W + (n + 1) := by
      rw [Fintype.card_option]
      omega
    exact hc ▸ result

section Column

variable {X : Type u} [Fintype X] [DecidableEq X]
variable [Fintype F] [DecidableEq F] [CharP F 2]

def oldEmbedding (col : X ↪ F) : X × F ↪ Vertex F where
  toFun w := .point (col w.1) w.2
  inj' := by
    rintro ⟨a, y⟩ ⟨b, z⟩ h
    have hx := Vertex.point.inj h
    exact Prod.ext (col.injective hx.1) hx.2

/-- For any selected reciprocal column pairs and any r different field
labels, insert the entire partial column and reindex the result onto Fin. -/
theorem partial_column (H : SimpleGraph X) (G : SimpleGraph (X × F)) [DecidableRel G.Adj]
    (col : X ↪ F) (fresh : ∀ x, col x ≠ 1) (A : Finset X) (mate : X → X)
    (closed : ∀ x ∈ A, mate x ∈ A) (partner_eq : ∀ x ∈ A, col (mate x) = partner (col x))
    (paired : ∀ x ∈ A, H.Adj x (mate x)) (hlift : ContainsLift G H col)
    (oldEdges : ∀ {w z}, G.Adj w z → (host F).Adj (oldEmbedding col w) (oldEmbedding col z))
    (regular : ∀ w, G.degree w = A.card) {r : ℕ} (labels : Fin r ↪ F) :
    Realized (Fintype.card X * Fintype.card F + r) A.card := by
  let P (i : Fin r) : Pending G (oldEmbedding col) := {
    matching := affineMatching G H col A mate closed partner_eq (fun x _ => fresh x)
      paired hlift (labels i)
    point := .point 1 (labels i)
    fresh := fun w h => fresh w.1 (Vertex.point.inj h).1.symm
    spokes := fun _ hw => affine_spoke col A (labels i) (fun x _ => fresh x) hw }
  have hs (i : Fin r) : (P i).matching.endpoints.card = A.card :=
    endpoints_card col A (labels i)
  have hp (i j : Fin r) (hne : i ≠ j) : Compatible (P i) (P j) := by
    have hlabel : labels i ≠ labels j := fun h => hne (labels.injective h)
    exact ⟨endpoints_disjoint col A hlabel, fun h => hlabel (Vertex.point.inj h).2⟩
  have h := repeated_insertions r A.card G (oldEmbedding col) oldEdges regular P hs hp
  simpa only [Fintype.card_prod] using h

end Column

#print axioms W68BinaryInsertions.extend_edges
#print axioms W68BinaryInsertions.transport
#print axioms W68BinaryInsertions.transport_compatible
#print axioms W68BinaryInsertions.repeated_insertions
#print axioms W68BinaryInsertions.partial_column

end W68BinaryInsertions
