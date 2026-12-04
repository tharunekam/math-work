import TemplateMass

namespace Erdos77AnchorCore

open scoped BigOperators
open Erdos77PatternCapacity

/-- A fixed clique witnesses the loss needed to lower a restricted cap. -/
theorem witness_card_le_cap_add_lost {V : Type*} (G : SimpleGraph V)
    (P : V → Prop) [DecidablePred P] (S : Finset V) (a : ℕ)
    (hS : G.IsClique (S : Set V)) (hcap : CapOn G P a) :
    S.card ≤ a + (S.filter (fun v => ¬ P v)).card := by
  classical
  let L := S.filter P
  let D := S.filter (fun v => ¬ P v)
  have hLS : L ⊆ S := by
    intro v hv
    exact (Finset.mem_filter.mp hv).1
  have hL := hcap L (hS.subset (Finset.coe_subset.mpr hLS))
    (fun v hv => (Finset.mem_filter.mp hv).2)
  have hsplit : L ∪ D = S := by
    ext v
    by_cases hv : P v <;> simp [L, D, hv]
  have hd : Disjoint L D := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    exact (Finset.mem_filter.mp hw).2 ((Finset.mem_filter.mp hv).2)
  have hc : L.card + D.card = S.card := by
    rw [← Finset.card_union_of_disjoint hd, hsplit]
  change S.card ≤ a + D.card
  omega

theorem residual_le_one_add_lost {V : Type*} (G : SimpleGraph V)
    (P : V → Prop) [DecidablePred P] (S : Finset V) (K a : ℕ)
    (hS : G.IsClique (S : Set V)) (hsize : S.card + 1 = K)
    (hcap : CapOn G P a) :
    K-a ≤ 1 + (S.filter (fun v => ¬ P v)).card := by
  have h := witness_card_le_cap_add_lost G P S a hS hcap
  omega

/-- Every clique in a fiber extends by its common witness core, even when
the new vertices' patterns differ outside that core. -/
theorem anchored_fiber_clique_cap {V : Type*} (G : SimpleGraph V)
    (S A : Finset V) (K : ℕ)
    (hG : CapOn G (fun _ => True) K)
    (hS : G.IsClique (S : Set V)) (hd : Disjoint S A)
    (hcross : ∀ s ∈ S, ∀ t ∈ A, G.Adj s t) :
    ∀ T ⊆ A, G.IsClique (T : Set V) → T.card ≤ K-S.card := by
  classical
  intro T hTA hT
  have hd' : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp hd hx (hTA hy)
  have hu : G.IsClique ((S ∪ T : Finset V) : Set V) := by
    intro x hx y hy hxy
    change x ∈ S ∪ T at hx
    change y ∈ S ∪ T at hy
    rcases Finset.mem_union.mp hx with hx | hx <;>
      rcases Finset.mem_union.mp hy with hy | hy
    · exact hS hx hy hxy
    · exact hcross x hx y (hTA hy)
    · exact (hcross y hy x (hTA hx)).symm
    · exact hT hx hy hxy
  have h := hG (S ∪ T) hu (fun _ _ => trivial)
  rw [Finset.card_union_of_disjoint hd'] at h
  omega

/-- Arbitrary fiber with common opposite-color cores has a Ramsey size cap. -/
theorem anchored_fiber_bound {V : Type*} (G : SimpleGraph V)
    (R B A : Finset V) (K : ℕ)
    (hr : CapOn G (fun _ => True) K)
    (hb : CapOn Gᶜ (fun _ => True) K)
    (hR : G.IsClique (R : Set V)) (hB : Gᶜ.IsClique (B : Set V))
    (hdR : Disjoint R A) (hdB : Disjoint B A)
    (hcrossR : ∀ s ∈ R, ∀ t ∈ A, G.Adj s t)
    (hcrossB : ∀ s ∈ B, ∀ t ∈ A, Gᶜ.Adj s t) :
    A.card ≤ SimpleGraph.classicalRamsey (K-R.card+1) (K-B.card+1)-1 := by
  by_contra! hn
  have hc : SimpleGraph.classicalRamsey (K-R.card+1) (K-B.card+1) ≤ A.card := by omega
  rcases Erdos77Bounds.clique_or_compl_of_classicalRamsey_le_card G
    (K-R.card+1) (K-B.card+1) A hc with ⟨S, hSA, hS⟩ | ⟨S, hSA, hS⟩
  · have hh := anchored_fiber_clique_cap G R A K hr hR hdR hcrossR S hSA hS.isClique
    have hs := hS.card_eq
    omega
  · have hh := anchored_fiber_clique_cap Gᶜ B A K hb hB hdB hcrossB S hSA hS.isClique
    have hs := hS.card_eq
    omega

/-- Sum the capacity over an arbitrary family of anchored fibers.
For a partition of new vertices, the sum of their cardinalities is the
number of anchored new vertices. No uniform edges between fibers needed. -/
theorem anchored_fiber_sum_bound {V I : Type*} (G : SimpleGraph V)
    (D : Finset I) (R B A : I → Finset V) (K : ℕ)
    (hr : CapOn G (fun _ => True) K)
    (hb : CapOn Gᶜ (fun _ => True) K)
    (hR : ∀ i ∈ D, G.IsClique (R i : Set V))
    (hB : ∀ i ∈ D, Gᶜ.IsClique (B i : Set V))
    (hdR : ∀ i ∈ D, Disjoint (R i) (A i))
    (hdB : ∀ i ∈ D, Disjoint (B i) (A i))
    (hcR : ∀ i ∈ D, ∀ s ∈ R i, ∀ t ∈ A i, G.Adj s t)
    (hcB : ∀ i ∈ D, ∀ s ∈ B i, ∀ t ∈ A i, Gᶜ.Adj s t) :
    (∑ i ∈ D, (A i).card) ≤
      ∑ i ∈ D, (SimpleGraph.classicalRamsey (K-(R i).card+1) (K-(B i).card+1)-1) := by
  exact Finset.sum_le_sum (fun i hi =>
    anchored_fiber_bound G (R i) (B i) (A i) K hr hb
      (hR i hi) (hB i hi) (hdR i hi) (hdB i hi) (hcR i hi) (hcB i hi))

#print axioms witness_card_le_cap_add_lost
#print axioms residual_le_one_add_lost
#print axioms anchored_fiber_clique_cap
#print axioms anchored_fiber_bound
#print axioms anchored_fiber_sum_bound

end Erdos77AnchorCore
