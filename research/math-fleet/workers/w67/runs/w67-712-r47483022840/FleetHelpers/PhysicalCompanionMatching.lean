import FleetHelpers.PhysicalPoolUncrossing

/-! Two type maps may differ at repeated fibres of unequal multiplicity.
Their simultaneous transversals are precisely injective selections of
type pairs whose two coordinate projections are injective. Candidate
source: no official compiler or axiom verdict yet. -/

namespace FleetHelpers.PhysicalMultiplicityLink

open Finset

variable {V A B : Type*} [DecidableEq V] [DecidableEq A] [DecidableEq B]

/-- A pair of different type maps, on a finite physical companion. -/
def companionPairMap (f : V → A) (g : V → B) (v : V) : A × B := (f v, g v)

/-- Separate injectivity at both roots implies that the pair image is
a bipartite matching, and that no original vertex is lost. -/
theorem companion_pair_matching (T : Finset V) (f : V → A) (g : V → B)
    (hf : Set.InjOn f (T : Set V)) (hg : Set.InjOn g (T : Set V)) :
    Set.InjOn (companionPairMap f g) (T : Set V) ∧
      Set.InjOn Prod.fst (T.image (companionPairMap f g) : Set (A × B)) ∧
      Set.InjOn Prod.snd (T.image (companionPairMap f g) : Set (A × B)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy hxy
    exact hf hx hy (congrArg Prod.fst hxy)
  · intro x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    exact congrArg (companionPairMap f g) (hf hu hv hxy)
  · intro x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    exact congrArg (companionPairMap f g) (hg hu hv hxy)

/-- Conversely, an injectively encoded matching gives injectivity of
both physical companion type maps. -/
theorem companion_of_pair_matching (T : Finset V) (f : V → A) (g : V → B)
    (hpair : Set.InjOn (companionPairMap f g) (T : Set V))
    (hf : Set.InjOn Prod.fst (T.image (companionPairMap f g) : Set (A × B)))
    (hg : Set.InjOn Prod.snd (T.image (companionPairMap f g) : Set (A × B))) :
    Set.InjOn f (T : Set V) ∧ Set.InjOn g (T : Set V) := by
  classical
  constructor
  · intro x hx y hy hxy
    exact hpair hx hy (hf (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) hxy)
  · intro x hx y hy hxy
    exact hpair hx hy (hg (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) hxy)

/-- The matching records one edge per original chosen vertex. -/
theorem companion_pair_card (T : Finset V) (f : V → A) (g : V → B)
    (hf : Set.InjOn f (T : Set V)) (hg : Set.InjOn g (T : Set V)) :
    (T.image (companionPairMap f g)).card = T.card := by
  exact card_image_of_injOn (companion_pair_matching T f g hf hg).1

end FleetHelpers.PhysicalMultiplicityLink
