import BoundedMinimal
import EdgeMinimal

namespace W402.EdgeMinimal

open SimpleGraph

private theorem degree_card {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    Nat.card (G.neighborSet v) = G.degree v := by
  rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]

/-- The bounded dyadic-cycle problem reduces to the connected two-defect cases in
which no two vertices of degree at least four are adjacent. Passing to the
quota-minimal spanning subgraph may disconnect it. That case is discharged by
strict vertex induction on a connected component. -/
theorem suffice_independent_high (bound : ℕ)
    (hard : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (a b : X),
      H.Connected → a ≠ b → ¬ H.Adj a b → H.degree a = 2 → H.degree b = 2 →
      3 ≤ Fintype.card X → Fintype.card X ≤ bound →
      (∀ z, z ≠ a → z ≠ b → 3 ≤ H.degree z) →
      (∀ w, H.Adj a w ∨ H.Adj b w → H.degree w = 3) →
      (∀ x y, H.Adj x y → 4 ≤ H.degree x → 4 ≤ H.degree y → False) → Dyadic H)
    (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V)
    (many : 3 ≤ Fintype.card V) (cap : Fintype.card V ≤ bound) (few : M.card ≤ 2)
    (floor : ∀ z, 2 ≤ G.degree z) (ordinary : ∀ z ∉ M, 3 ≤ G.degree z) : Dyadic G := by
  classical
  have allN (n : ℕ) : ∀ (X : Type) [Fintype X] (J : SimpleGraph X) [DecidableRel J.Adj]
      (S : Finset X), Fintype.card X = n → 3 ≤ Fintype.card X → Fintype.card X ≤ bound →
      S.card ≤ 2 → (∀ z, 2 ≤ J.degree z) → (∀ z ∉ S, 3 ≤ J.degree z) → Dyadic J := by
    refine Nat.strong_induction_on n ?_
    intro order ih X _ J _ S orderX smallX capX fewS floorJ ordinaryJ
    apply W402.suffice_two_nonadjacent_bounded order ?_ X J S smallX orderX.le fewS floorJ ordinaryJ
    intro Y _ F _ a b _ ab far atA atB lo hi ordinaryF nearF
    let quota (z : Y) := if z = a ∨ z = b then 2 else 3
    have boundedQuota (z : Y) : quota z ≤ 3 := by dsimp [quota]; split <;> decide
    have feasible (z : Y) : quota z ≤ Nat.card (F.neighborSet z) := by
      rw [degree_card]
      by_cases za : z = a
      · subst z
        simp [quota, atA]
      by_cases zb : z = b
      · subst z
        simp [quota, atB]
      simpa [quota, za, zb] using ordinaryF z za zb
    obtain ⟨K, sub, keeps, independent⟩ := independent_high_vertices F quota boundedQuota feasible
    have quotaK (z : Y) : quota z ≤ K.degree z := by simpa only [degree_card] using keeps z
    have floorK (z : Y) : 2 ≤ K.degree z := by
      apply le_trans _ (quotaK z)
      dsimp [quota]
      split <;> decide
    have ordinaryK (z : Y) (za : z ≠ a) (zb : z ≠ b) : 3 ≤ K.degree z := by
      simpa [quota, za, zb] using quotaK z
    have degLe (z : Y) : K.degree z ≤ F.degree z := SimpleGraph.degree_le_of_le sub
    have atKA : K.degree a = 2 := le_antisymm ((degLe a).trans_eq atA) (floorK a)
    have atKB : K.degree b = 2 := le_antisymm ((degLe b).trans_eq atB) (floorK b)
    have farK : ¬ K.Adj a b := fun edge => far (sub edge)
    have cycleK : Dyadic K := by
      by_cases connectedK : K.Connected
      · apply hard Y K a b connectedK ab farK atKA atKB lo (by omega) ordinaryK
        · intro w edge
          have other : w ≠ a ∧ w ≠ b := by
            rcases edge with left | right
            · exact ⟨left.ne.symm, fun eq => farK (eq ▸ left)⟩
            · exact ⟨fun eq => farK (eq ▸ right.symm), right.ne.symm⟩
          have original := nearF w (edge.imp (fun e => sub e) (fun e => sub e))
          exact le_antisymm ((degLe w).trans_eq original) (ordinaryK w other.1 other.2)
        · simpa only [degree_card] using independent
      · apply W402.reduce_disconnected K {a,b} lo connectedK _ floorK _ _
        · simp [ab]
        · intro z hz
          have away : z ≠ a ∧ z ≠ b := by simpa using hz
          exact ordinaryK z away.1 away.2
        · intro Z _ L _ D lower less fewD floorL ordinaryL
          exact ih (Fintype.card Z) (by omega) Z L D rfl lower (by omega) fewD floorL ordinaryL
    obtain ⟨k, hk, ring⟩ := cycleK
    exact ⟨k, hk, ring.mono_right sub⟩
  exact allN _ V G M rfl many cap few floor ordinary

#print axioms suffice_independent_high

end W402.EdgeMinimal
