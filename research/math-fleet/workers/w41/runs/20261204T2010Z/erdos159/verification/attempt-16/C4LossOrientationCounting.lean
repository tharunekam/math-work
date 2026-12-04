import C4PrivateLoss
import C4RepresentativeEdges
import C4OrientedBudget

/-!
# Counting actual private-swap losses as representative-edge orientations

Every loss is an old positive root. Thus the sum of the loss-set cardinalities
is exactly the number of ordered root pairs in the loss relation. In a C4-free
graph, a loss fiber is a singleton; its chosen private representative must be
that singleton and is adjacent to the representative used for the swap.

These facts put the actual loss relation inside the actual representative
graph. An edge family excluding all loss orientations then satisfies the
two-orientation budget. Primary optimality is needed separately to bound
mixed vertices by losses; this graph-capacity step needs only independence.
-/

namespace Erdos159Research

open SimpleGraph Finset

universe u
variable {V : Type u} (G : SimpleGraph V)

/-- Every lost fiber belongs to an old positive root, directly from the loss definition. -/
theorem privateSwapLosses_subset_positive (I : Finset V) (v x : V) :
    privateSwapLosses G I v x ⊆ positivePrivateRoots G I := by
  classical
  intro u hu
  exact Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hu).1

/-- Ordered pairs of positive roots recording the actual one-swap loss relation. -/
noncomputable def privateLossOrientations (I : Finset V) (p : V → V) :
    Finset (positivePrivateRoots G I × positivePrivateRoots G I) := by
  classical
  exact Finset.univ.filter (fun ab =>
    (ab.2 : V) ∈ privateSwapLosses G I (ab.1 : V) (p (ab.1 : V)))

@[simp] theorem mem_privateLossOrientations {I : Finset V} {p : V → V}
    {ab : positivePrivateRoots G I × positivePrivateRoots G I} :
    ab ∈ privateLossOrientations G I p ↔
      (ab.2 : V) ∈ privateSwapLosses G I (ab.1 : V) (p (ab.1 : V)) := by
  classical
  simp only [privateLossOrientations, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The fiber above one source root is in bijection with its entire actual loss set. -/
theorem privateLossOrientations_fiber_card [DecidableEq V]
    (I : Finset V) (p : V → V) (a : positivePrivateRoots G I) :
    ((privateLossOrientations G I p).filter (fun ab => ab.1 = a)).card =
      (privateSwapLosses G I (a : V) (p (a : V))).card := by
  classical
  apply Finset.card_bij (fun ab _ => (ab.2 : V))
  · intro ab hab
    have ha : ab.1 = a := (Finset.mem_filter.mp hab).2
    have hloss := (mem_privateLossOrientations G).mp (Finset.mem_filter.mp hab).1
    simpa only [ha] using hloss
  · intro ab hab cd hcd heq
    apply Prod.ext
    · exact ((Finset.mem_filter.mp hab).2).trans (Finset.mem_filter.mp hcd).2.symm
    · exact Subtype.ext heq
  · intro b hb
    let b' : positivePrivateRoots G I :=
      ⟨b, privateSwapLosses_subset_positive G I (a : V) (p (a : V)) hb⟩
    refine ⟨(a, b'), ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨(mem_privateLossOrientations G).mpr hb, rfl⟩

/-- Summing the loss-set sizes counts the ordered loss relation exactly once. -/
theorem privateLossOrientations_card (I : Finset V) (p : V → V) :
    (privateLossOrientations G I p).card =
      ∑ v ∈ positivePrivateRoots G I, (privateSwapLosses G I v (p v)).card := by
  classical
  calc
    (privateLossOrientations G I p).card =
        ∑ a : positivePrivateRoots G I,
          ((privateLossOrientations G I p).filter (fun ab => ab.1 = a)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ = ∑ a : positivePrivateRoots G I,
        (privateSwapLosses G I (a : V) (p (a : V))).card := by
      apply Finset.sum_congr rfl
      intro a _
      exact privateLossOrientations_fiber_card G I p a
    _ = ∑ v ∈ positivePrivateRoots G I,
        (privateSwapLosses G I v (p v)).card := by
      rw [Finset.univ_eq_attach]
      exact Finset.sum_attach (positivePrivateRoots G I)
        (fun v : V => (privateSwapLosses G I v (p v)).card)

/-- A loss orientation is an actual edge between the selected private representatives. -/
theorem privateLossOrientations_adj [Fintype V]
    (hc4 : CommonNeighborUnique G) {I : Finset V} (hI : G.IsIndepSet I)
    (p : V → V) (hp : ∀ v ∈ positivePrivateRoots G I, PrivateNeighbor G I v (p v))
    {ab : positivePrivateRoots G I × positivePrivateRoots G I}
    (hab : ab ∈ privateLossOrientations G I p) :
    (representativeGraph G (positivePrivateRoots G I) p).Adj ab.1 ab.2 := by
  classical
  have hloss := (mem_privateLossOrientations G).mp hab
  have hx := hp (ab.1 : V) ab.1.property
  obtain ⟨_, r, hsingle, hxr, _⟩ :=
    (private_swap_loss_iff G hc4 hI hx).mp hloss
  have hpr : p (ab.2 : V) = r := by
    apply Finset.mem_singleton.mp
    rw [← hsingle]
    exact (mem_privateFinset G).mpr (hp (ab.2 : V) ab.2.property)
  change G.Adj (p (ab.1 : V)) (p (ab.2 : V))
  simpa only [hpr] using hxr

/-- Actual excluded representative edges and actual losses share one exact graph budget. -/
theorem private_loss_oriented_budget [Fintype V] [DecidableRel G.Adj]
    (hc4 : CommonNeighborUnique G) {I : Finset V} (hI : G.IsIndepSet I)
    (p : V → V) (hp : ∀ v ∈ positivePrivateRoots G I, PrivateNeighbor G I v (p v))
    {F : Finset (Sym2 (positivePrivateRoots G I))}
    (hF : F ⊆ (representativeGraph G (positivePrivateRoots G I) p).edgeFinset)
    (havoid : ∀ a b : positivePrivateRoots G I,
      (b : V) ∈ privateSwapLosses G I (a : V) (p (a : V)) → s(a, b) ∉ F) :
    2 * F.card +
      (∑ v ∈ positivePrivateRoots G I, (privateSwapLosses G I v (p v)).card) ≤
        2 * (representativeGraph G (positivePrivateRoots G I) p).edgeFinset.card := by
  classical
  have hbudget := excluded_edges_ordered_pair_budget
    (representativeGraph G (positivePrivateRoots G I) p) hF
    (privateLossOrientations G I p)
    (fun ab hab => privateLossOrientations_adj G hc4 hI p hp hab)
    (fun ab hab => havoid ab.1 ab.2 ((mem_privateLossOrientations G).mp hab))
  rwa [privateLossOrientations_card G I p] at hbudget

end Erdos159Research
