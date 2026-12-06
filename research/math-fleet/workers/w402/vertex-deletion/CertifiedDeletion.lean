import SaturatedPlacement

namespace W402.EdgeMinimal

open SimpleGraph

/-- A deletion certificate on a finite partial graph proves the dyadic-cycle
conclusion for every compatible completion. The surviving marks can differ
from the original two marks. The degree floor for vertices outside the
embedding is three, since both original marks are represented. -/
theorem delete_certified_pattern {A V : Type} [Fintype A] [Fintype V]
    [DecidableEq A] [DecidableEq V]
    (F : SimpleGraph A) [DecidableRel F.Adj] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : A ↪ V) (edges : ∀ {x y}, F.Adj x y → G.Adj (f x) (f y))
    (removed newMarks : Finset A) (cut : removed.Nonempty) (proper : ∃ y, y ∉ removed)
    (few : newMarks.card ≤ 2) (saturated : ∀ x ∈ removed, G.degree (f x) ≤ F.degree x)
    (lower : A → ℕ) (floor : ∀ y, lower y ≤ G.degree (f y))
    (outsideOrdinary : ∀ z, (∀ y, f y ≠ z) → 3 ≤ G.degree z)
    (numeric : ∀ y ∉ removed,
      (if y ∈ newMarks then 2 else 3) + (F.neighborFinset y ∩ removed).card ≤ max (lower y) (F.degree y))
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H) : Dyadic G := by
  classical
  let s : Set V := {v | v ∉ removed.map f}
  let marked : Finset s := Finset.univ.filter fun z => z.val ∈ newMarks.map f
  let embedding : s ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have included : marked.map embedding ⊆ newMarks.map f := by
    intro v hv
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hv
    exact (Finset.mem_filter.mp hz).2
  have fewActual : marked.card ≤ 2 := by
    simpa only [Finset.card_map] using (Finset.card_le_card included).trans
      (show (newMarks.map f).card ≤ 2 by simpa only [Finset.card_map] using few)
  obtain ⟨inside, hin⟩ := cut
  obtain ⟨outside, hout⟩ := proper
  have omittedVertex : ∃ v, v ∉ s := ⟨f inside, fun h => h (Finset.mem_map_of_mem f hin)⟩
  let remains : s := ⟨f outside, fun h => hout ((Finset.mem_map' f).mp h)⟩
  let cost (z : s) := (G.neighborFinset z.val \ s.toFinset).card
  have complement (v : V) : G.neighborFinset v \ s.toFinset = G.neighborFinset v ∩ removed.map f := by
    ext w
    simp [s]
  have budget (z : s) : (if z ∈ marked then 2 else 3) + cost z ≤ G.degree z.val := by
    by_cases named : ∃ y, f y = z.val
    · obtain ⟨y, hy⟩ := named
      have yr : y ∉ removed := fun h => z.property (hy ▸ Finset.mem_map_of_mem f h)
      have inMarks : z ∈ marked ↔ y ∈ newMarks := by
        change z ∈ Finset.univ.filter _ ↔ _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hy, Finset.mem_map']
      have actualCost : cost z = (F.neighborFinset y ∩ removed).card := by
        change (G.neighborFinset z.val \ s.toFinset).card = _
        rw [complement, ← hy, lost_neighbors_of_image F G f edges removed saturated y, Finset.card_map]
      have bound := (numeric y yr).trans (max_le (floor y) (degree_of_embedding F G f edges y))
      rw [actualCost]
      have atZ := bound.trans (congrArg G.degree hy).le
      by_cases markedY : y ∈ newMarks
      · rw [if_pos (inMarks.mpr markedY)]
        simpa only [if_pos markedY] using atZ
      · rw [if_neg (fun markedZ => markedY (inMarks.mp markedZ))]
        simpa only [if_neg markedY] using atZ
    · have fresh : ∀ y, f y ≠ z.val := fun y eq => named ⟨y, eq⟩
      have zero : cost z = 0 := by
        change (G.neighborFinset z.val \ s.toFinset).card = 0
        rw [complement, no_loss_outside_image F G f edges removed saturated z.val fresh, Finset.card_empty]
      have three := outsideOrdinary z.val fresh
      rw [zero, Nat.add_zero]
      split <;> omega
  apply delete_with_degree_budget G s remains omittedVertex marked fewActual cost (fun _ => le_rfl) _ _ smaller
  · intro z
    have bound := budget z
    by_cases member : z ∈ marked
    · simpa only [if_pos member] using bound
    · rw [if_neg member] at bound
      omega
  · intro z absent
    simpa only [if_neg absent] using budget z

#print axioms delete_certified_pattern

end W402.EdgeMinimal
