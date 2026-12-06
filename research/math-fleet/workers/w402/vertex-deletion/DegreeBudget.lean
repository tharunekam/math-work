import TightReduction

namespace W402.EdgeMinimal

open SimpleGraph

/-- Deleting a set of vertices loses exactly the neighbors lying outside the
retained vertex set. -/
theorem degreeLoss {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Set V) [DecidablePred (· ∈ s)] (v : s) :
    (G.induce s).degree v + (G.neighborFinset v.val \ s.toFinset).card = G.degree v.val := by
  classical
  have kept : (G.neighborFinset v.val ∩ s.toFinset).card = (G.induce s).degree v := by
    rw [← SimpleGraph.map_neighborFinset_induce (G := G) v, Finset.card_map, card_neighborFinset_eq_degree]
  simpa only [kept, card_neighborFinset_eq_degree] using
    Finset.card_inter_add_card_sdiff (G.neighborFinset v.val) s.toFinset

/-- A nonempty proper vertex deletion can be discharged by the induction
hypothesis when retained vertices can pay for their lost neighbors, with
at most two vertices allowed to retain degree exactly two. -/
theorem delete_with_degree_budget {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : Set V) [DecidablePred (· ∈ s)]
    (remaining : s) (omitted : ∃ v, v ∉ s) (marked : Finset s) (few : marked.card ≤ 2)
    (budget : s → ℕ) (pays : ∀ z : s, (G.neighborFinset z.val \ s.toFinset).card ≤ budget z)
    (base : ∀ z : s, 2 + budget z ≤ G.degree z.val)
    (rest : ∀ z : s, z ∉ marked → 3 + budget z ≤ G.degree z.val)
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H) : Dyadic G := by
  classical
  let H := G.induce s
  have floor (z : s) : 2 ≤ H.degree z := by
    have exactLoss := degreeLoss G s z
    have cost := pays z
    have enough := base z
    change 2 ≤ (G.induce s).degree z
    omega
  have ordinary (z : s) (outside : z ∉ marked) : 3 ≤ H.degree z := by
    have exactLoss := degreeLoss G s z
    have cost := pays z
    have enough := rest z outside
    change 3 ≤ (G.induce s).degree z
    omega
  obtain ⟨v, absent⟩ := omitted
  have less : Fintype.card s < Fintype.card V := Fintype.card_subtype_lt absent
  have many : 3 ≤ Fintype.card s := (floor remaining).trans_lt (H.degree_lt_card_verts remaining)
  obtain ⟨k, hk, ring⟩ := smaller s H marked many less few floor ordinary
  exact ⟨k, hk, ring.trans ⟨SimpleGraph.Copy.induce G s⟩⟩

/-- Pass the strict vertex induction hypothesis to the edge-minimal case. -/
theorem suffice_independent_high_with_smaller (bound : ℕ)
    (hard : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (a b : X),
      H.Connected → a ≠ b → ¬ H.Adj a b → H.degree a = 2 → H.degree b = 2 →
      3 ≤ Fintype.card X → Fintype.card X ≤ bound →
      (∀ z, z ≠ a → z ≠ b → 3 ≤ H.degree z) →
      (∀ w, H.Adj a w ∨ H.Adj b w → H.degree w = 3) →
      (∀ x y, H.Adj x y → 4 ≤ H.degree x → 4 ≤ H.degree y → False) →
      (∀ (Y : Type) [Fintype Y] (J : SimpleGraph Y) [DecidableRel J.Adj] (D : Finset Y),
        3 ≤ Fintype.card Y → Fintype.card Y < Fintype.card X → D.card ≤ 2 →
        (∀ z, 2 ≤ J.degree z) → (∀ z ∉ D, 3 ≤ J.degree z) → Dyadic J) → Dyadic H)
    (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V)
    (many : 3 ≤ Fintype.card V) (cap : Fintype.card V ≤ bound) (few : M.card ≤ 2)
    (floor : ∀ z, 2 ≤ G.degree z) (ordinary : ∀ z ∉ M, 3 ≤ G.degree z) : Dyadic G := by
  classical
  have allN (n : ℕ) : ∀ (X : Type) [Fintype X] (J : SimpleGraph X) [DecidableRel J.Adj]
      (D : Finset X), Fintype.card X = n → 3 ≤ Fintype.card X → Fintype.card X ≤ bound →
      D.card ≤ 2 → (∀ z, 2 ≤ J.degree z) → (∀ z ∉ D, 3 ≤ J.degree z) → Dyadic J := by
    refine Nat.strong_induction_on n ?_
    intro order ih X _ J _ D cardX smallX capX fewD floorJ ordinaryJ
    apply suffice_independent_high order ?_ X J D smallX cardX.le fewD floorJ ordinaryJ
    intro Y _ H _ a b connected ab far atA atB lo hi rest near apart
    apply hard Y H a b connected ab far atA atB lo (by omega) rest near apart
    intro Z _ K _ S lower less fewS floorK ordinaryK
    exact ih (Fintype.card Z) (by omega) Z K S rfl lower (by omega) fewS floorK ordinaryK
  exact allN _ V G M rfl many cap few floor ordinary

#print axioms degreeLoss
#print axioms delete_with_degree_budget
#print axioms suffice_independent_high_with_smaller

end W402.EdgeMinimal
