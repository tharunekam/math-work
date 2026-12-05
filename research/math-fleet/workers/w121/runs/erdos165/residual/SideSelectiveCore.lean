import RamseyMinimalSignedCoreGraph

namespace Erdos165.SideSelectiveCore

open Erdos165.SignedPartialSplitting Erdos165.SplitHallCapacity
open Erdos165.MinimalSignedCore Erdos165.MinimalSignedCoreGraph

variable {V Q : Type*} [DecidableEq V] [DecidableEq Q]

private theorem partition_card {P : Type*} [DecidableEq P]
    (A B : Finset P) (h : B ⊆ A) :
    (A \ B).card + B.card = A.card := by
  classical
  have hp : (A \ B) ∪ B = A := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (hx | hx)
      · exact hx.1
      · exact h hx
    · intro hx
      by_cases hb : x ∈ B
      · exact Or.inr hb
      · exact Or.inl ⟨hx,hb⟩
  have hd : Disjoint (A \ B) B := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hb
    exact (Finset.mem_sdiff.mp hx).2 hb
  have hc := congrArg Finset.card hp
  rw [Finset.card_union_of_disjoint hd] at hc
  exact hc

/-- Minimal failure is equivalent to deficit one and strict expansion of
every nonempty deletion's disabled blocker set. -/
theorem minimal_iff_disabled_cut (B : Finset V → Finset Q)
    (hm : BlockerMonotone B) (U : Finset V) :
    MinimalFailure B U ↔
      (B U).card + 1 = U.card ∧
        ∀ T ⊆ U, T.Nonempty →
          (B U \ B (U \ T)).card + 1 ≤ T.card := by
  classical
  constructor
  · intro h
    refine ⟨exact_deficit B hm U h, ?_⟩
    intro T hTU hT
    exact support_expansion B hm U T (B U \ B (U \ T)) h hTU hT
      (fun x hx => (Finset.mem_sdiff.mp hx).1)
      (Finset.disjoint_left.mpr (fun x hx hy => (Finset.mem_sdiff.mp hx).2 hy))
  · rintro ⟨hdef,hcut⟩
    refine ⟨by omega, ?_⟩
    intro W hWU hne
    let T := U \ W
    have hTU : T ⊆ U := fun x hx => (Finset.mem_sdiff.mp hx).1
    have hT : T.Nonempty := by
      by_contra hn
      apply hne
      apply Finset.Subset.antisymm hWU
      intro x hx
      by_contra hxW
      exact hn ⟨x,Finset.mem_sdiff.mpr ⟨hx,hxW⟩⟩
    have hcomp : U \ T = W := by
      ext x
      change x ∈ U \ (U \ W) ↔ x ∈ W
      simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨hx,hn⟩
        by_contra hw
        exact hn ⟨hx,hw⟩
      · intro hw
        exact ⟨hWU hw,fun h => h.2 hw⟩
    have hbc := hcut T hTU hT
    rw [hcomp] at hbc
    have hpart := partition_card U W hWU
    have hbpart := partition_card (B U) (B W) (hm hWU)
    change T.card + W.card = U.card at hpart
    omega

/-- Removing one chosen sign side, rather than the entire trace, disables
a mixed blocker. Minimality forces strict expansion for all simultaneous
side choices, including the unsplit traces. -/
theorem side_cover_expansion (E sign : V → V → Prop) (side : V → Prop)
    (S X U T J : Finset V)
    (hmin : MinimalFailure (blockers E sign S X) U)
    (hTU : T ⊆ U) (hT : T.Nonempty) (hJ : J ⊆ blockers E sign S X U)
    (hcover : ∀ x ∈ J, ∀ u ∈ U, E x u →
      (x ∉ X ∨ (sign x u ↔ side x)) → u ∈ T) :
    J.card + 1 ≤ T.card := by
  classical
  apply support_expansion (blockers E sign S X) (blockers_mono E sign S X)
    U T J hmin hTU hT hJ
  refine Finset.disjoint_left.mpr ?_
  intro x hx hb
  rcases Finset.mem_union.mp hb with ha | hs
  · obtain ⟨hxSX,u,hu,he⟩ := (mem_unsplitBlocked E S X (U \ T) x).mp ha
    have hnotX := (Finset.mem_sdiff.mp hxSX).2
    exact (Finset.mem_sdiff.mp hu).2
      (hcover x hx u (Finset.mem_sdiff.mp hu).1 he (Or.inl hnotX))
  · obtain ⟨_,u,hu,v,hv,heu,hev,hdiff⟩ :=
      (mem_splitBlocked E sign X (U \ T) x).mp hs
    have hside : (sign x u ↔ side x) ∨ (sign x v ↔ side x) := by tauto
    rcases hside with h | h
    · exact (Finset.mem_sdiff.mp hu).2
        (hcover x hx u (Finset.mem_sdiff.mp hu).1 heu (Or.inr h))
    · exact (Finset.mem_sdiff.mp hv).2
        (hcover x hx v (Finset.mem_sdiff.mp hv).1 hev (Or.inr h))

/-- Conversely, the side-cover inequality for all nonempty deletions
characterizes minimality, provided the full set has deficit one. -/
theorem minimal_of_all_side_covers (E sign : V → V → Prop)
    (S X U : Finset V)
    (hdef : (blockers E sign S X U).card + 1 = U.card)
    (hcover : ∀ (side : V → Prop) (T J : Finset V),
      T ⊆ U → T.Nonempty → J ⊆ blockers E sign S X U →
      (∀ x ∈ J, ∀ u ∈ U, E x u →
        (x ∉ X ∨ (sign x u ↔ side x)) → u ∈ T) →
      J.card + 1 ≤ T.card) :
    MinimalFailure (blockers E sign S X) U := by
  classical
  apply (minimal_iff_disabled_cut (blockers E sign S X)
    (blockers_mono E sign S X) U).mpr
  refine ⟨hdef,?_⟩
  intro T hTU hT
  let J := blockers E sign S X U \ blockers E sign S X (U \ T)
  let side : V → Prop := fun x =>
    ¬ ∃ u ∈ U \ T, E x u ∧ sign x u
  apply hcover side T J hTU hT (fun x hx => (Finset.mem_sdiff.mp hx).1)
  intro x hx u hu he h
  by_contra hnotT
  have hu' : u ∈ U \ T := Finset.mem_sdiff.mpr ⟨hu,hnotT⟩
  have hnx := (Finset.mem_sdiff.mp hx).2
  have hxold := (Finset.mem_sdiff.mp hx).1
  rcases Finset.mem_union.mp hxold with ha | hb
  · have hxSX := ((mem_unsplitBlocked E S X U x).mp ha).1
    exact hnx (Finset.mem_union.mpr (Or.inl
      ((mem_unsplitBlocked E S X (U \ T) x).mpr ⟨hxSX,u,hu',he⟩)))
  · have hxX := ((mem_splitBlocked E sign X U x).mp hb).1
    have heq := h.resolve_left (fun hn => hn hxX)
    change (sign x u ↔ ¬ ∃ v ∈ U \ T, E x v ∧ sign x v) at heq
    by_cases hsign : sign x u
    · exact (heq.mp hsign) ⟨u,hu',he,hsign⟩
    · have hex : ∃ v ∈ U \ T, E x v ∧ sign x v := by
        by_contra hn
        exact hsign (heq.mpr hn)
      obtain ⟨v,hv,hev,hvsign⟩ := hex
      exact hnx (Finset.mem_union.mpr (Or.inr
        ((mem_splitBlocked E sign X (U \ T) x).mpr
          ⟨hxX,u,hu',v,hv,he,hev,fun hh => hsign (hh.mpr hvsign)⟩)))

end Erdos165.SideSelectiveCore

#print axioms Erdos165.SideSelectiveCore.minimal_iff_disabled_cut
#print axioms Erdos165.SideSelectiveCore.side_cover_expansion
#print axioms Erdos165.SideSelectiveCore.minimal_of_all_side_covers
