import C4PrivateSwap
import C4PrivateBalance

/-!
# Actual gains and losses under a private-neighbor swap

The distinguished old and new roots are removed before counting changes.
A lost positive fiber is a singleton in a C4-free graph, but an adjacent
old private vertex alone is not sufficient: a simultaneous two-support
replacement prevents loss. The two-orientation exclusion below retains
that condition exactly. These are research helpers, not the Ramsey root.
-/

namespace Erdos159Research

open SimpleGraph Finset

universe u
variable {V : Type u} (G : SimpleGraph V)

/-- An old two-root vertex that becomes private after replacing `v` by `x`. -/
def SwapReplacement (I : Finset V) (u v x q : V) : Prop :=
  q ∉ I ∧ G.Adj u q ∧ G.Adj v q ∧
    (∀ z ∈ I, G.Adj q z → z = u ∨ z = v) ∧ ¬ G.Adj x q

/-- Gained positive fibers on the common surviving roots. -/
noncomputable def privateSwapGains (I : Finset V) (v x : V) : Finset V := by
  classical
  exact (positivePrivateRoots G (insert x (I.erase v))).erase x \
    (positivePrivateRoots G I).erase v

/-- Lost positive fibers on the common surviving roots. -/
noncomputable def privateSwapLosses (I : Finset V) (v x : V) : Finset V := by
  classical
  exact (positivePrivateRoots G I).erase v \
    (positivePrivateRoots G (insert x (I.erase v))).erase x

theorem mem_privateSwapGains [DecidableEq V] {I : Finset V} {v x u : V}
    (hx : x ∉ I) :
    u ∈ privateSwapGains G I v x ↔
      u ∈ I.erase v ∧ ¬ (∃ q, PrivateNeighbor G I u q) ∧
        ∃ q, PrivateNeighbor G (insert x (I.erase v)) u q := by
  classical
  have hux : u ∈ I → u ≠ x := fun hu heq => hx (heq ▸ hu)
  simp only [privateSwapGains, Finset.mem_sdiff, Finset.mem_erase,
    mem_positivePrivateRoots, PrivateNeighbor, Finset.mem_insert]
  constructor
  · rintro ⟨⟨hne, hsurvive, hnew⟩, hnotold⟩
    obtain ⟨huv, hu⟩ := hsurvive.resolve_left hne
    exact ⟨⟨huv, hu⟩, fun hold => hnotold ⟨huv, hu, hold⟩, hnew⟩
  · rintro ⟨⟨huv, hu⟩, hzero, hnew⟩
    exact ⟨⟨hux hu, Or.inr ⟨huv, hu⟩, hnew⟩, fun h => hzero h.2.2⟩

theorem mem_privateSwapLosses [DecidableEq V] {I : Finset V} {v x u : V}
    (hx : x ∉ I) :
    u ∈ privateSwapLosses G I v x ↔
      u ∈ I.erase v ∧ (∃ q, PrivateNeighbor G I u q) ∧
        ¬ (∃ q, PrivateNeighbor G (insert x (I.erase v)) u q) := by
  classical
  have hux : u ∈ I → u ≠ x := fun hu heq => hx (heq ▸ hu)
  simp only [privateSwapLosses, Finset.mem_sdiff, Finset.mem_erase,
    mem_positivePrivateRoots, PrivateNeighbor, Finset.mem_insert]
  constructor
  · rintro ⟨⟨huv, hu, hold⟩, hnotnew⟩
    exact ⟨⟨huv, hu⟩, hold, fun h => hnotnew ⟨hux hu, Or.inr ⟨huv, hu⟩, h⟩⟩
  · rintro ⟨⟨huv, hu⟩, hold, hzero⟩
    exact ⟨⟨huv, hu, hold⟩, fun h => hzero h.2.2⟩

/-- All hypotheses for a private swap are discharged before using optimality. -/
theorem privateSwapGains_card_le_losses [Finite V] {I : Finset V}
    (hI : IsPrivateOptimalMaximum G I) {v x : V}
    (hv : v ∈ I) (hx : PrivateNeighbor G I v x) :
    (privateSwapGains G I v x).card ≤ (privateSwapLosses G I v x).card := by
  classical
  exact private_swap_gains_le_losses G hI hv hx
    (private_swap_isMaximumIndepSet G hI.1 hv hx)
    (privateNeighbor_swap_reverse G hI.1.isIndepSet hv hx)

/-- An unchanged root stays positive through an old survivor or a replacement. -/
theorem private_swap_positive_iff [DecidableEq V]
    {I : Finset V} {u v x : V} (hI : G.IsIndepSet I)
    (hu : u ∈ I) (huv : u ≠ v) (hx : PrivateNeighbor G I v x) :
    (∃ q, PrivateNeighbor G (insert x (I.erase v)) u q) ↔
      (∃ q, PrivateNeighbor G I u q ∧ ¬ G.Adj x q) ∨
        ∃ q, SwapReplacement G I u v x q := by
  constructor
  · rintro ⟨q, hq⟩
    rcases (privateNeighbor_swap_of_ne_iff G hI hu huv hx).mp hq with hold | hnew
    · exact Or.inl ⟨q, hold⟩
    · exact Or.inr ⟨q, hnew⟩
  · rintro (⟨q, hq⟩ | ⟨q, hq⟩)
    · exact ⟨q, (privateNeighbor_swap_of_ne_iff G hI hu huv hx).mpr (Or.inl hq)⟩
    · exact ⟨q, (privateNeighbor_swap_of_ne_iff G hI hu huv hx).mpr (Or.inr hq)⟩

/-- New positive roots with no old private vertices arise exactly from replacements. -/
theorem private_swap_gain_replacement_iff [DecidableEq V]
    {I : Finset V} {u v x : V} (hI : G.IsIndepSet I)
    (hu : u ∈ I) (huv : u ≠ v) (hx : PrivateNeighbor G I v x)
    (hzero : ¬ ∃ q, PrivateNeighbor G I u q) :
    u ∈ privateSwapGains G I v x ↔ ∃ q, SwapReplacement G I u v x q := by
  rw [mem_privateSwapGains G hx.1]
  constructor
  · rintro ⟨_, _, hnew⟩
    rcases (private_swap_positive_iff G hI hu huv hx).mp hnew with hold | hrep
    · obtain ⟨q, hq, _⟩ := hold
      exact (hzero ⟨q, hq⟩).elim
    · exact hrep
  · intro hrep
    exact ⟨Finset.mem_erase.mpr ⟨huv, hu⟩, hzero,
      (private_swap_positive_iff G hI hu huv hx).mpr (Or.inr hrep)⟩

/-- Exact loss criterion; an old private vertex meeting `x` may be replaced. -/
theorem private_swap_lost_fiber_iff [Fintype V] [DecidableEq V]
    (hc4 : CommonNeighborUnique G) {I : Finset V} {u v x : V}
    (hI : G.IsIndepSet I) (hu : u ∈ I) (huv : u ≠ v)
    (hx : PrivateNeighbor G I v x) :
    ((∃ q, PrivateNeighbor G I u q) ∧
      ¬ (∃ q, PrivateNeighbor G (insert x (I.erase v)) u q)) ↔
      ∃ p, privateFinset G I u = {p} ∧ G.Adj x p ∧
        ¬ (∃ q, SwapReplacement G I u v x q) := by
  classical
  constructor
  · rintro ⟨⟨p, hp⟩, hnone⟩
    have hall : ∀ r, PrivateNeighbor G I u r → G.Adj x r := by
      intro r hr
      by_contra havoid
      apply hnone
      exact ⟨r, (privateNeighbor_swap_of_ne_iff G hI hu huv hx).mpr
        (Or.inl ⟨hr, havoid⟩)⟩
    have hxu : x ≠ u := fun h => hx.1 (h.symm ▸ hu)
    have hsingle : privateFinset G I u = {p} := by
      ext r
      constructor
      · intro hr
        have hrp := (mem_privateFinset G).mp hr
        exact Finset.mem_singleton.mpr
          (hc4 hxu (hall r hrp) hrp.2.1 (hall p hp) hp.2.1)
      · intro hr
        rcases Finset.mem_singleton.mp hr with rfl
        exact (mem_privateFinset G).mpr hp
    refine ⟨p, hsingle, hall p hp, ?_⟩
    intro hrep
    exact hnone ((private_swap_positive_iff G hI hu huv hx).mpr (Or.inr hrep))
  · rintro ⟨p, hsingle, hxp, hrep⟩
    have hp : PrivateNeighbor G I u p := by
      apply (mem_privateFinset G).mp
      rw [hsingle]
      exact Finset.mem_singleton_self p
    refine ⟨⟨p, hp⟩, ?_⟩
    intro hnew
    rcases (private_swap_positive_iff G hI hu huv hx).mp hnew with hold | hnew
    · obtain ⟨q, hq, havoid⟩ := hold
      have hqp : q = p := by
        apply Finset.mem_singleton.mp
        rw [← hsingle]
        exact (mem_privateFinset G).mpr hq
      exact havoid (hqp.symm ▸ hxp)
    · exact hrep hnew

/-- A literal set-membership form of the loss criterion on all surviving roots. -/
theorem private_swap_loss_iff [Fintype V] [DecidableEq V]
    (hc4 : CommonNeighborUnique G) {I : Finset V} {u v x : V}
    (hI : G.IsIndepSet I) (hx : PrivateNeighbor G I v x) :
    u ∈ privateSwapLosses G I v x ↔
      u ∈ I.erase v ∧ ∃ p, privateFinset G I u = {p} ∧ G.Adj x p ∧
        ¬ (∃ q, SwapReplacement G I u v x q) := by
  rw [mem_privateSwapLosses G hx.1]
  constructor
  · rintro ⟨hu, hold, hnew⟩
    exact ⟨hu, (private_swap_lost_fiber_iff G hc4 hI
      (Finset.mem_of_mem_erase hu) (Finset.mem_erase.mp hu).1 hx).mp ⟨hold, hnew⟩⟩
  · rintro ⟨hu, hdata⟩
    exact ⟨hu, (private_swap_lost_fiber_iff G hc4 hI
      (Finset.mem_of_mem_erase hu) (Finset.mem_erase.mp hu).1 hx).mpr hdata⟩

/-- One eligible replacement already excludes the corresponding loss orientation. -/
theorem swapReplacement_not_mem_losses [DecidableEq V]
    {I : Finset V} {u v x q : V} (hI : G.IsIndepSet I)
    (hu : u ∈ I) (huv : u ≠ v) (hx : PrivateNeighbor G I v x)
    (hq : SwapReplacement G I u v x q) : u ∉ privateSwapLosses G I v x := by
  intro hloss
  have hnone := ((mem_privateSwapLosses G hx.1).mp hloss).2.2
  exact hnone ⟨q, (privateNeighbor_swap_of_ne_iff G hI hu huv hx).mpr (Or.inr hq)⟩

/-- Both orientations are excluded for an exact two-root vertex avoiding both representatives. -/
theorem two_support_excludes_both_losses [DecidableEq V]
    {I : Finset V} {u v x y q : V} (hI : G.IsIndepSet I)
    (hu : u ∈ I) (hv : v ∈ I) (huv : u ≠ v)
    (hx : PrivateNeighbor G I u x) (hy : PrivateNeighbor G I v y)
    (hqI : q ∉ I) (huq : G.Adj u q) (hvq : G.Adj v q)
    (hsupport : ∀ z ∈ I, G.Adj q z → z = u ∨ z = v)
    (hxq : ¬ G.Adj x q) (hyq : ¬ G.Adj y q) :
    v ∉ privateSwapLosses G I u x ∧ u ∉ privateSwapLosses G I v y := by
  constructor
  · apply swapReplacement_not_mem_losses G hI hv huv.symm hx
    exact ⟨hqI, hvq, huq, fun z hz hqz => (hsupport z hz hqz).symm, hxq⟩
  · apply swapReplacement_not_mem_losses G hI hu huv hy
    exact ⟨hqI, huq, hvq, hsupport, hyq⟩

end Erdos159Research
