import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Powerset

namespace Erdos77Deletion

variable {V : Type*}

/-- Remove at most one vertex per forbidden nonempty set. -/
theorem exists_subset_avoiding_family (s : Finset V) (F : Finset (Finset V))
    (hF : ∀ e ∈ F, e.Nonempty) :
    ∃ t ⊆ s, (∀ e ∈ F, ¬ e ⊆ t) ∧ s.card ≤ t.card + F.card := by
  classical
  let pick : {e // e ∈ F} → V := fun e => Classical.choose (hF e.1 e.2)
  have hpick (e : {e // e ∈ F}) : pick e ∈ e.1 :=
    Classical.choose_spec (hF e.1 e.2)
  let D : Finset V := F.attach.image pick
  refine ⟨s \ D, Finset.sdiff_subset, ?_, ?_⟩
  · intro e he het
    let x : {e // e ∈ F} := ⟨e, he⟩
    have hmem : pick x ∈ s \ D := het (hpick x)
    have hD : pick x ∈ D :=
      Finset.mem_image.mpr ⟨x, Finset.mem_attach F x, rfl⟩
    exact (Finset.mem_sdiff.mp hmem).2 hD
  · have hD : D.card ≤ F.card := by
      calc
        D.card ≤ F.attach.card := Finset.card_image_le
        _ = F.card := Finset.card_attach
    exact Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add_left hD _)

/-- All cliques of the requested size inside a fixed finite vertex set. -/
noncomputable def cliquesIn (G : SimpleGraph V) (s : Finset V) (k : ℕ) :
    Finset (Finset V) := by
  classical
  exact s.powerset.filter (G.IsNClique k)

theorem mem_cliquesIn (G : SimpleGraph V) (s e : Finset V) (k : ℕ) :
    e ∈ cliquesIn G s k ↔ e ⊆ s ∧ G.IsNClique k e := by
  classical
  simp [cliquesIn]

/-- Clique-only alteration, with the number of actual cliques as its cost. -/
theorem exists_subset_no_clique (G : SimpleGraph V) (s : Finset V) {k : ℕ}
    (hk : 0 < k) :
    ∃ t ⊆ s, (∀ e ⊆ t, ¬ G.IsNClique k e) ∧
      s.card ≤ t.card + (cliquesIn G s k).card := by
  classical
  have hnonempty : ∀ e ∈ cliquesIn G s k, e.Nonempty := by
    intro e he
    have hc := ((mem_cliquesIn G s e k).mp he).2.card_eq
    exact Finset.card_pos.mp (hc ▸ hk)
  obtain ⟨t, hts, havoid, hcard⟩ :=
    exists_subset_avoiding_family s (cliquesIn G s k) hnonempty
  refine ⟨t, hts, ?_, hcard⟩
  intro e het he
  exact havoid e ((mem_cliquesIn G s e k).mpr ⟨het.trans hts, he⟩) het

/-- A Ramsey bound on clique-free subsets gives an exact finite alteration bound. -/
theorem card_le_bound_add_clique_count (G : SimpleGraph V) (s : Finset V)
    {k A : ℕ} (hk : 0 < k)
    (hbound : ∀ t ⊆ s, (∀ e ⊆ t, ¬ G.IsNClique k e) → t.card ≤ A) :
    s.card ≤ A + (cliquesIn G s k).card := by
  obtain ⟨t, hts, hfree, hcard⟩ := exists_subset_no_clique G s hk
  exact hcard.trans (Nat.add_le_add_right (hbound t hts hfree) _)

end Erdos77Deletion

#print axioms Erdos77Deletion.exists_subset_avoiding_family
#print axioms Erdos77Deletion.exists_subset_no_clique
#print axioms Erdos77Deletion.card_le_bound_add_clique_count
