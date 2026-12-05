import RamseySplitHallCapacity

namespace Erdos165.SplitHallAttainment

open Erdos165.SignedPartialSplitting Erdos165.SplitHallCapacity

variable {V : Type*} [DecidableEq V]

/-- Choose the other label from a forbidden false label when a true-sign
neighbor occurs; in the absence of one use false. -/
noncomputable def referenceLabel (E sign : V → V → Prop) (X U : Finset V) (x : V) : Bool := by
  classical
  exact if x ∈ X ∧ ∃ u ∈ U, E x u ∧ sign x u then true else false

theorem referenceLabel_true (E sign : V → V → Prop) (X U : Finset V) (x : V) :
    referenceLabel E sign X U x = true ↔
      x ∈ X ∧ ∃ u ∈ U, E x u ∧ sign x u := by
  classical
  by_cases h : x ∈ X ∧ ∃ u ∈ U, E x u ∧ sign x u <;>
    simp [referenceLabel, h]

theorem referenceLabel_false_of_not_mem (E sign : V → V → Prop) (X U : Finset V)
    (x : V) (hx : x ∉ X) : referenceLabel E sign X U x = false := by
  classical
  simp [referenceLabel, hx]

/-- Distinct selected base vertices of an independent set do not create
an edge, no matter which fixed label is chosen on each vertex. -/
theorem no_edge_on_independent_labels (E sign : V → V → Prop) (X I : Finset V)
    (hI : Independent E I) (l : V → Bool) {u v : V} (hu : u ∈ I) (hv : v ∈ I) :
    ¬ splitRel E X sign (u,l u) (v,l v) := by
  intro h
  rcases h with h | h
  · exact h.2.2 (congrArg l h.2.1)
  · exact hI u hu v hv h.1

/-- Every reference vertex outside the two blocker sets admits its
chosen label simultaneously against all of U. -/
theorem no_cross_edge (E sign : V → V → Prop) (S X U : Finset V)
    (hUS : Disjoint U S) {x u : V}
    (hx : x ∈ S \ (unsplitBlocked E S X U ∪ splitBlocked E sign X U))
    (hu : u ∈ U) :
    ¬ splitRel E X sign (x,referenceLabel E sign X U x) (u,false) := by
  classical
  have hxS := (Finset.mem_sdiff.mp hx).1
  have hnA : x ∉ unsplitBlocked E S X U := by
    intro h
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_union.mpr (Or.inl h))
  have hnB : x ∉ splitBlocked E sign X U := by
    intro h
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_union.mpr (Or.inr h))
  intro h
  rcases h with hf | ⟨he, hh⟩
  · have heq : x = u := hf.2.1
    exact (Finset.disjoint_left.mp hUS) hu (heq ▸ hxS)
  · have hxX : x ∈ X := by
      by_contra hn
      apply hnA
      exact (mem_unsplitBlocked E S X U x).mpr
        ⟨Finset.mem_sdiff.mpr ⟨hxS, hn⟩, u, hu, he⟩
    have hsign : (referenceLabel E sign X U x = false) ↔ sign x u :=
      hh.resolve_left (fun h => h.1 hxX)
    by_cases ht : sign x u
    · have hl : referenceLabel E sign X U x = true :=
        (referenceLabel_true E sign X U x).mpr ⟨hxX, u, hu, he, ht⟩
      have hzero := hsign.mpr ht
      rw [hl] at hzero
      cases hzero
    · have hn : referenceLabel E sign X U x ≠ false := fun h => ht (hsign.mp h)
      have hl : referenceLabel E sign X U x = true := by
        cases heq : referenceLabel E sign X U x <;> simp_all
      obtain ⟨_, v, hv, hev, htv⟩ := (referenceLabel_true E sign X U x).mp hl
      exact hnB ((mem_splitBlocked E sign X U x).mpr
        ⟨hxX, u, hu, v, hv, he, hev, fun h => ht (h.mpr htv)⟩)

/-- The signed Hall upper profile is attained for each independent outside
set, by occupying every available reference fiber. Together with the upper
module this gives the exact finite rank profile without an optimization
or occupancy assumption. -/
theorem hall_profile_attained (E sign : V → V → Prop)
    (W S X Y U : Finset V)
    (hX : X ⊆ S) (hS : S ⊆ W \ Y)
    (hSi : Independent E S)
    (hU : U ⊆ (W \ Y) \ S) (hUi : Independent E U)
    (hE : TriangleFree E) (hs : ∀ u v, sign u v ↔ sign v u) :
    ∃ D ⊆ splitVertices W X Y, Independent (splitRel E X sign) D ∧
      D.card + (unsplitBlocked E S X U).card + (splitBlocked E sign X U).card
        = S.card + U.card := by
  classical
  let A := unsplitBlocked E S X U
  let B := splitBlocked E sign X U
  let K := S \ (A ∪ B)
  let f : V → V × Bool := fun x => (x,referenceLabel E sign X U x)
  let g : V → V × Bool := fun x => (x,false)
  let D := K.image f ∪ U.image g
  have hKS : K ⊆ S := fun x hx => (Finset.mem_sdiff.mp hx).1
  have hUS : Disjoint U S := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hxS
    exact (Finset.mem_sdiff.mp (hU hx)).2 hxS
  have hD : D ⊆ splitVertices W X Y := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      by_cases hl : referenceLabel E sign X U x = false
      · have hmem : x ∈ W \ Y := hS (hKS hx)
        change (x,referenceLabel E sign X U x) ∈ splitVertices W X Y
        rw [hl]
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨x,hmem,rfl⟩))
      · have ht : referenceLabel E sign X U x = true := by
          cases heq : referenceLabel E sign X U x <;> simp_all
        have hxX := ((referenceLabel_true E sign X U x).mp ht).1
        change (x,referenceLabel E sign X U x) ∈ splitVertices W X Y
        rw [ht]
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨x,hxX,rfl⟩))
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
      have huW := (Finset.mem_sdiff.mp (hU hu)).1
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨u,huW,rfl⟩))
  have hDi : Independent (splitRel E X sign) D := by
    intro p hp q hq
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      rcases Finset.mem_union.mp hq with hq | hq
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hq
        exact no_edge_on_independent_labels E sign X S hSi
          (referenceLabel E sign X U) (hKS hx) (hKS hy)
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hq
        exact no_cross_edge E sign S X U hUS hx hu
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
      rcases Finset.mem_union.mp hq with hq | hq
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
        intro h
        exact no_cross_edge E sign S X U hUS hx hu
          (split_symm E X sign hE hs _ _ h)
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
        exact no_edge_on_independent_labels E sign X U hUi (fun _ => false) hu hv
  have hDis : Disjoint (K.image f) (U.image g) := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp hq
    obtain ⟨x, hx, hxp⟩ := Finset.mem_image.mp hp
    obtain ⟨u, hu, hup⟩ := Finset.mem_image.mp hq
    have heq : x = u := congrArg Prod.fst (hxp.trans hup.symm)
    exact (Finset.disjoint_left.mp hUS) hu (heq ▸ hKS hx)
  have hCardD : D.card = K.card + U.card := by
    unfold D
    rw [Finset.card_union_of_disjoint hDis,
      Finset.card_image_of_injective _ (fun u v h => congrArg Prod.fst h),
      Finset.card_image_of_injective _ (fun u v h => congrArg Prod.fst h)]
  have hAS : A ⊆ S := by
    intro x hx
    exact (Finset.mem_sdiff.mp ((mem_unsplitBlocked E S X U x).mp hx).1).1
  have hBS : B ⊆ S := by
    intro x hx
    exact hX ((mem_splitBlocked E sign X U x).mp hx).1
  have hAB : Disjoint A B := by
    refine Finset.disjoint_left.mpr ?_
    intro x ha hb
    exact (Finset.mem_sdiff.mp ((mem_unsplitBlocked E S X U x).mp ha).1).2
      ((mem_splitBlocked E sign X U x).mp hb).1
  have hPartition : K ∪ (A ∪ B) = S := by
    ext x
    change x ∈ (S \ (A ∪ B)) ∪ (A ∪ B) ↔ x ∈ S
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · intro h
      rcases h with h | h | h
      · exact h.1
      · exact hAS h
      · exact hBS h
    · intro h
      tauto
  have hPartitionDis : Disjoint K (A ∪ B) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hab
    exact (Finset.mem_sdiff.mp hx).2 hab
  have hCount := congrArg Finset.card hPartition
  rw [Finset.card_union_of_disjoint hPartitionDis,
    Finset.card_union_of_disjoint hAB] at hCount
  refine ⟨D,hD,hDi,?_⟩
  change D.card + A.card + B.card = S.card + U.card
  omega

/-- The Hall demands characterize rank at most the reference size. -/
theorem rankLE_iff_hall_signing (E sign : V → V → Prop)
    (W S X Y : Finset V)
    (hX : X ⊆ S) (hS : S ⊆ W \ Y) (hSi : Independent E S)
    (hE : TriangleFree E) (hs : ∀ u v, sign u v ↔ sign v u) :
    RankLE (splitRel E X sign) (splitVertices W X Y) S.card ↔
      ∀ U ⊆ (W \ Y) \ S, Independent E U →
        U.card ≤ (unsplitBlocked E S X U).card + (splitBlocked E sign X U).card := by
  constructor
  · intro h U hU hi
    obtain ⟨D,hD,hDi,hcount⟩ :=
      hall_profile_attained E sign W S X Y U hX hS hSi hU hi hE hs
    have hb := h D hD hDi
    omega
  · exact rankLE_of_hall_signing E sign W S X Y hX (hX.trans hS)

end Erdos165.SplitHallAttainment

#print axioms Erdos165.SplitHallAttainment.referenceLabel_true
#print axioms Erdos165.SplitHallAttainment.referenceLabel_false_of_not_mem
#print axioms Erdos165.SplitHallAttainment.no_edge_on_independent_labels
#print axioms Erdos165.SplitHallAttainment.no_cross_edge
#print axioms Erdos165.SplitHallAttainment.hall_profile_attained
#print axioms Erdos165.SplitHallAttainment.rankLE_iff_hall_signing
