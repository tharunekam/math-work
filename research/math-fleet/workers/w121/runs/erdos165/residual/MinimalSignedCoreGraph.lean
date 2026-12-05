import RamseySplitHallCapacity
import RamseyMinimalSignedCore

namespace Erdos165.MinimalSignedCoreGraph

open Erdos165.SignedPartialSplitting Erdos165.SplitHallCapacity Erdos165.MinimalSignedCore

variable {V : Type*} [DecidableEq V]

noncomputable def blockers (E sign : V → V → Prop) (S X U : Finset V) : Finset V :=
  unsplitBlocked E S X U ∪ splitBlocked E sign X U

theorem blocker_disjoint (E sign : V → V → Prop) (S X U : Finset V) :
    Disjoint (unsplitBlocked E S X U) (splitBlocked E sign X U) := by
  refine Finset.disjoint_left.mpr ?_
  intro x ha hb
  exact (Finset.mem_sdiff.mp ((mem_unsplitBlocked E S X U x).mp ha).1).2
    ((mem_splitBlocked E sign X U x).mp hb).1

theorem blockers_mono (E sign : V → V → Prop) (S X : Finset V) :
    BlockerMonotone (blockers E sign S X) := by
  intro T U hTU x hx
  rcases Finset.mem_union.mp hx with ha | hb
  · obtain ⟨hx, u, hu, he⟩ := (mem_unsplitBlocked E S X T x).mp ha
    exact Finset.mem_union.mpr (Or.inl ((mem_unsplitBlocked E S X U x).mpr
      ⟨hx, u, hTU hu, he⟩))
  · obtain ⟨hx, u, hu, v, hv, heu, hev, hne⟩ :=
      (mem_splitBlocked E sign X T x).mp hb
    exact Finset.mem_union.mpr (Or.inr ((mem_splitBlocked E sign X U x).mpr
      ⟨hx, u, hTU hu, v, hTU hv, heu, hev, hne⟩))

theorem oversized_has_minimal_core (E sign : V → V → Prop)
    (W S X Y : Finset V) (n : ℕ)
    (hX : X ⊆ S) (hXW : X ⊆ W \ Y)
    (hE : TriangleFree E) (hs : ∀ u v, sign u v ↔ sign v u)
    (horder : ∀ (R : (V × Bool) → (V × Bool) → Prop)
      (T : Finset (V × Bool)), TriangleFree R → RankLE R T S.card → T.card ≤ n)
    (hsize : n < (W \ Y).card + X.card) :
    ∃ U ⊆ (W \ Y) \ S, Independent E U ∧
      MinimalFailure (blockers E sign S X) U := by
  obtain ⟨T, hT, hTi, hbad⟩ :=
    oversized_split_forces_hall_deficit E sign W S X Y n hX hXW hE hs horder hsize
  have hbad' : (blockers E sign S X T).card < T.card := by
    unfold blockers
    rw [Finset.card_union_of_disjoint (blocker_disjoint E sign S X T)]
    exact hbad
  obtain ⟨U, hUT, hUmin⟩ := exists_minimal_failure (blockers E sign S X) T hbad'
  refine ⟨U, hUT.trans hT, ?_, hUmin⟩
  intro u hu v hv
  exact hTi u (hUT hu) v (hUT hv)

theorem split_blocker_persists (E sign : V → V → Prop) (S X U : Finset V)
    (hmin : MinimalFailure (blockers E sign S X) U)
    {u x : V} (hu : u ∈ U) (hx : x ∈ splitBlocked E sign X U) :
    x ∈ splitBlocked E sign X (U.erase u) := by
  have hp := (erase_persistence (blockers E sign S X)
    (blockers_mono E sign S X) U hmin hu).2
  have hmem : x ∈ blockers E sign S X U := Finset.mem_union.mpr (Or.inr hx)
  rw [← hp] at hmem
  rcases Finset.mem_union.mp hmem with ha | hb
  · exact False.elim ((Finset.mem_sdiff.mp
      ((mem_unsplitBlocked E S X (U.erase u) x).mp ha).1).2
      ((mem_splitBlocked E sign X U x).mp hx).1)
  · exact hb

theorem unsplit_blocker_persists (E sign : V → V → Prop) (S X U : Finset V)
    (hmin : MinimalFailure (blockers E sign S X) U)
    {u x : V} (hu : u ∈ U) (hx : x ∈ unsplitBlocked E S X U) :
    x ∈ unsplitBlocked E S X (U.erase u) := by
  have hp := (erase_persistence (blockers E sign S X)
    (blockers_mono E sign S X) U hmin hu).2
  have hmem : x ∈ blockers E sign S X U := Finset.mem_union.mpr (Or.inl hx)
  rw [← hp] at hmem
  rcases Finset.mem_union.mp hmem with ha | hb
  · exact ha
  · exact False.elim ((Finset.mem_sdiff.mp
      ((mem_unsplitBlocked E S X U x).mp hx).1).2
      ((mem_splitBlocked E sign X (U.erase u) x).mp hb).1)

/-- Each nonempty blocker subfamily needs more outside support vertices
than blocker labels in a minimal deficient set. -/
theorem core_support_expansion (E sign : V → V → Prop) (S X U T J : Finset V)
    (hmin : MinimalFailure (blockers E sign S X) U)
    (hTU : T ⊆ U) (hT : T.Nonempty) (hJ : J ⊆ blockers E sign S X U)
    (hcover : ∀ x ∈ J, ∀ u ∈ U, E x u → u ∈ T) :
    J.card + 1 ≤ T.card := by
  apply support_expansion (blockers E sign S X) (blockers_mono E sign S X)
    U T J hmin hTU hT hJ
  refine Finset.disjoint_left.mpr ?_
  intro x hx hb
  rcases Finset.mem_union.mp hb with ha | hs
  · obtain ⟨_, u, hu, he⟩ := (mem_unsplitBlocked E S X (U \ T) x).mp ha
    exact (Finset.mem_sdiff.mp hu).2 (hcover x hx u (Finset.mem_sdiff.mp hu).1 he)
  · obtain ⟨_, u, hu, _, _, he, _, _⟩ := (mem_splitBlocked E sign X (U \ T) x).mp hs
    exact (Finset.mem_sdiff.mp hu).2 (hcover x hx u (Finset.mem_sdiff.mp hu).1 he)

end Erdos165.MinimalSignedCoreGraph

#print axioms Erdos165.MinimalSignedCoreGraph.blocker_disjoint
#print axioms Erdos165.MinimalSignedCoreGraph.blockers_mono
#print axioms Erdos165.MinimalSignedCoreGraph.oversized_has_minimal_core
#print axioms Erdos165.MinimalSignedCoreGraph.split_blocker_persists
#print axioms Erdos165.MinimalSignedCoreGraph.unsplit_blocker_persists
#print axioms Erdos165.MinimalSignedCoreGraph.core_support_expansion
