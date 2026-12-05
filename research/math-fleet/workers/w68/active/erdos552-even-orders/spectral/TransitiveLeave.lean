import PrimeGraph
import PrimeTransitive

namespace W68PrimeGraph

open SimpleGraph W18Defect

private theorem defect_comap_adj {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (G : SimpleGraph W) (i j : V) :
    (defectGraph (G.comap e)).Adj i j ↔ (defectGraph G).Adj (e i) (e j) := by
  change (i ≠ j ∧ (G.comap e).commonNeighbors i j = ∅) ↔
    (e i ≠ e j ∧ G.commonNeighbors (e i) (e j) = ∅)
  simp only [Set.eq_empty_iff_forall_notMem, SimpleGraph.mem_commonNeighbors, SimpleGraph.comap_adj]
  constructor
  · rintro ⟨ne, empty⟩
    refine ⟨fun h => ne (e.injective h), ?_⟩
    intro u
    obtain ⟨v, rfl⟩ := e.surjective u
    exact empty v
  · rintro ⟨ne, empty⟩
    exact ⟨fun h => ne (congrArg e h), fun v => empty (e v)⟩

/-- On an odd prime number of vertices a regular graph of degree at least three
whose zero-codegree leave is vertex-transitive contains a four-cycle. -/
theorem c4_of_prime_transitive_leave {p k : ℕ} [Fact p.Prime] [NeZero p]
    {V : Type*} [Fintype V] (size : Fintype.card V = p) (odd : Odd p)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hk : 3 ≤ k)
    (reg : ∀ v, G.degree v = k)
    (transitive : ∀ x y : V, ∃ σ : defectGraph G ≃g defectGraph G, σ x = y) :
    (cycleGraph 4).IsContained G := by
  classical
  obtain ⟨e, preserves⟩ := W68PrimeOrder.transitiveRelationCyclic size (defectGraph G).Adj
    (by
      intro x y
      obtain ⟨σ, moves⟩ := transitive x y
      exact ⟨σ.toEquiv, fun _ _ => σ.map_adj_iff, moves⟩)
  let F := G.comap e
  let iso : F ≃g G := SimpleGraph.Iso.comap e G
  have regF (i : Fin p) : F.degree i = k := (iso.degree_eq i).symm.trans (reg (iso i))
  have inv (t i j : Fin p) :
      (defectGraph F).Adj (i + t) (j + t) ↔ (defectGraph F).Adj i j :=
    (defect_comap_adj e G (i+t) (j+t)).trans ((preserves t i j).trans (defect_comap_adj e G i j).symm)
  let shift (t : Fin p) : defectGraph F ≃g defectGraph F :=
    { toEquiv :=
        { toFun := fun i => i+t
          invFun := fun i => i-t
          left_inv := fun i => add_sub_cancel_right i t
          right_inv := fun i => sub_add_cancel i t }
      map_rel_iff' := inv t _ _ }
  by_contra free
  exact prime_no_translation_leave odd F hk regF
    (fun h => free ((isContained_congr_right iso).mp h)) shift (fun _ _ => rfl)

end W68PrimeGraph
