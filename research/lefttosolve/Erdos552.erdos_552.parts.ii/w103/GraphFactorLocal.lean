import GraphToughness
import GraphDegree

namespace Ramsey552.GraphFactorLocal
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A deletion factor of degree deg(v)−k leaves a spanning k-regular graph. -/
theorem complement_factor (G F : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
    (sub : F ≤ G) (k : Nat) (lower : ∀ v, k ≤ G.degree v)
    (deleted : ∀ v, F.degree v = G.degree v-k) :
    ∃ H : SimpleGraph V, H ≤ G ∧ ∀ [DecidableRel H.Adj] (v : V), H.degree v = k := by
  classical
  refine ⟨G \ F, sdiff_le, ?_⟩
  intro _ v
  have hsub : F.neighborFinset v ⊆ G.neighborFinset v := by
    intro w h
    exact (G.mem_neighborFinset v w).mpr (sub ((F.mem_neighborFinset v w).mp h))
  change ((G \ F).neighborFinset v).card = k
  rw [SimpleGraph.neighborFinset_sdiff, Finset.card_sdiff_of_subset hsub,
      G.card_neighborFinset_eq_degree, F.card_neighborFinset_eq_degree, deleted]
  have := lower v
  omega

/-- Cuts of size zero or one. At the empty cut the exceptional count is
zero whenever the connected graph has even total demand. -/
theorem small_cut (G : SimpleGraph V) [DecidableRel G.Adj]
    (free : ¬ (cycleGraph 4).IsContained G) (S T : Finset V) (disj : Disjoint S T)
    (d b : Nat) (lower : ∀ v, d ≤ G.degree v) (scale : 15*Fintype.card V+240*d<16*(d*d))
    (large : b+1 ≤ d) (small : S.card+T.card ≤ 1) (f : V → Nat)
    (fl : ∀ v, 1 ≤ f v) (fu : ∀ v, f v ≤ b) (q : Nat)
    (empty : S = ∅ → T = ∅ → q = 0)
    (odd : q ≤ Nat.card (G.induce (↑((S ∪ T)ᶜ : Finset V) : Set V)).ConnectedComponent) :
    (q : Int) ≤ (∑ v ∈ S, (f v : Int)) +
      (∑ v ∈ T, (((G.neighborFinset v) \ S).card : Int)) - ∑ v ∈ T, (f v : Int) := by
  classical
  have qsmall : q ≤ 1 := by
    by_contra! h
    have two : 2 ≤ Nat.card (G.induce (↑((S ∪ T)ᶜ : Finset V) : Set V)).ConnectedComponent := by omega
    have hit := GraphToughness.component_bound G free d lower (S ∪ T) scale two
    rw [Finset.card_union_of_disjoint disj] at hit
    omega
  by_cases z : S = ∅
  · subst S
    by_cases w : T = ∅
    · simp [w,empty rfl w]
    · have card : T.card = 1 := by
        have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr w)
        simp only [Finset.card_empty,zero_add] at small
        omega
      obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp card
      simp only [Finset.sum_empty, Finset.sum_singleton, Finset.sdiff_empty, zero_add, G.card_neighborFinset_eq_degree]
      have := fu v
      have := lower v
      omega
  · have spos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr z)
    have t0 : T = ∅ := Finset.card_eq_zero.mp (by omega)
    have card : S.card = 1 := by omega
    obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp card
    simp only [t0, Finset.sum_singleton, Finset.sum_empty, add_zero, sub_zero]
    have := fl v
    omega

end Ramsey552.GraphFactorLocal

#print axioms Ramsey552.GraphFactorLocal.complement_factor
#print axioms Ramsey552.GraphFactorLocal.small_cut
