import W868Draft.FixedBadRim
import W868Draft.HistoryListHost

/-! # Realization of prescribed forbidden-colour lists and the fixed rim obstruction. -/

set_option autoImplicit false
set_option warningAsError true

namespace W868.HistoryEdgeLists

open SimpleGraph W868.TracePrecolouring

universe u

/-- Exact forbidden lists for all edges of an arbitrary exterior graph. -/
theorem exists_history_for_lists {V : Type u} (B : SimpleGraph V) (F : V → V → ℕ → Prop)
    (fs : ∀ u v n, F u v n → F v u n) :
    ∃ (W : Type u) (H : SimpleGraph (W ⊕ V)) (d : W → W → ℕ),
      H.comap Sum.inr = B ∧ (H.comap Sum.inl).CliqueFree 3 ∧
      Good (H.comap Sum.inl) d ∧ (∃ a, EndOK H d a) ∧
      (H.CliqueFree 4 ↔ B.CliqueFree 4) ∧ (Covered H ↔ Covered B) ∧
      ∀ b, (∃ a, Good H (combine d b a)) ↔ Good B b ∧
        ∀ u v, B.Adj u v → ¬ F u v (b u v) := by
  obtain ⟨T,G,q,⟨t⟩,free,sym,hard⟩ := exists_fixed_bad_rim
  exact ⟨Past V T,listHost G B F,historyLabel q,rfl,history_triangle_free G free,
    history_good G free B F q sym,list_host_ends G B F q,list_host_four_iff G free B F,
    list_host_covered_iff G free B F,list_host_exact G free q sym hard t B F fs⟩

/-- The individually compatible end-neighbourhoods do not permit a joint extension,
even when the exterior contains just one edge. The unlabelled host is coverable. -/
theorem two_ends_do_not_extend :
    ∃ (W : Type) (H : SimpleGraph (W ⊕ Bool)) (d : W → W → ℕ),
      H.comap Sum.inr = ⊤ ∧ (H.comap Sum.inl).CliqueFree 3 ∧
      H.CliqueFree 4 ∧ Covered H ∧ Good (H.comap Sum.inl) d ∧
      (∃ a, EndOK H d a) ∧ ∀ b a, ¬ Good H (combine d b a) := by
  classical
  let B : SimpleGraph Bool := ⊤
  have free3 : B.CliqueFree 3 := cliqueFree_of_card_lt (G := B) (by decide)
  have free4 : B.CliqueFree 4 := cliqueFree_of_card_lt (G := B) (by decide)
  have covered : Covered B := by
    refine ⟨fun _ _ => 0,⟨fun _ _ => rfl,?_⟩⟩
    intro x y z _ xy xz yz _ _ _
    exact free3 {x,y,z} (is3Clique_triple_iff.mpr ⟨xy,xz,yz⟩)
  obtain ⟨W,H,d,outer,old,oldGood,ends,cliques,covers,lists⟩ :=
    exists_history_for_lists B (fun _ _ _ => True) (fun _ _ _ h => h)
  refine ⟨W,H,d,outer,old,cliques.mpr free4,covers.mpr covered,oldGood,ends,?_⟩
  intro b a good
  have allowed := ((lists b).mp ⟨a,good⟩).2
  exact allowed false true (show false ≠ true by decide) trivial

end W868.HistoryEdgeLists

#print axioms W868.HistoryEdgeLists.exists_history_for_lists
#print axioms W868.HistoryEdgeLists.two_ends_do_not_extend
