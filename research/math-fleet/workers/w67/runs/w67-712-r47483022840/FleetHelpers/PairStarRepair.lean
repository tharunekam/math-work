import FleetHelpers.PairStarRestoration

namespace FleetHelpers.PairStarRepair

open Finset FleetHelpers.PairStarRestoration

variable {V : Type*} [DecidableEq V]

/-- Doubly linked pairs in the prescribed new common neighbourhood. -/
def conflicts (F : Finset (Finset V)) (a b : V) (W : Finset V) :=
  (W.powersetCard 2).filter (fun P =>
    insert a P ∈ stripped F a b ∧ insert b P ∈ stripped F a b)

/-- Remove the first rooted triple on each conflict. -/
def cutBase (F : Finset (Finset V)) (a b : V) (W : Finset V) :=
  stripped F a b \ (conflicts F a b W).image (insert a)

/-- Rebuild the star at the prescribed pair on the repaired family. -/
def retune (F : Finset (Finset V)) (a b : V) (W : Finset V) :=
  restore (cutBase F a b W) a b W

theorem independentAfterCut (F : Finset (Finset V)) (a b : V) (W : Finset V) :
    independentCommon (cutBase F a b W) a b W := by
  intro x hx y hy xy
  by_cases right : triple b x y ∈ cutBase F a b W
  · left
    intro left
    have pair : ({x,y} : Finset V) ∈ W.powersetCard 2 := by
      apply mem_powersetCard.mpr
      refine ⟨?_, by simp [xy]⟩
      intro z hz
      rcases mem_insert.mp hz with rfl | sz
      · exact hx
      · exact (mem_singleton.mp sz).symm ▸ hy
    have hit : ({x,y} : Finset V) ∈ conflicts F a b W :=
      mem_filter.mpr ⟨pair, (mem_sdiff.mp left).1, (mem_sdiff.mp right).1⟩
    exact (mem_sdiff.mp left).2 (mem_image.mpr ⟨_, hit, rfl⟩)
  · exact Or.inr right

theorem missingAfterCut (F : Finset (Finset V)) (a b : V) (W : Finset V) :
    missing (cutBase F a b W) a b :=
  fun T h => stripMissing F a b T (mem_sdiff.mp h).1

theorem retuneSafe (F : Finset (Finset V)) (a b : V) (W : Finset V)
    (ab : a ≠ b) (safe : ¬F.ContainsCompleteHypergraph 3 4) :
    ¬(retune F a b W).ContainsCompleteHypergraph 3 4 := by
  apply restoreSafe _ a b W ab (missingAfterCut F a b W) _ (independentAfterCut F a b W)
  rintro ⟨Q, size, clique⟩
  exact stripSafe F a b safe ⟨Q, size, fun T ht => (mem_sdiff.mp (clique ht)).1⟩

theorem retuneUniform (F : Finset (Finset V)) (a b : V) (W : Finset V)
    (ab : a ≠ b) (outside : ∀ v ∈ W, v ≠ a ∧ v ≠ b) (u : F.IsUniform 3) :
    (retune F a b W).IsUniform 3 :=
  restoreUniform _ a b W ab outside (fun T ht => stripUniform F a b u T (mem_sdiff.mp ht).1)

theorem retuneCard (F : Finset (Finset V)) (a b : V) (W : Finset V)
    (outside : ∀ v ∈ W, v ≠ a ∧ v ≠ b) :
    (retune F a b W).card + (coedges F a b).card + (conflicts F a b W).card =
      F.card + W.card := by
  classical
  let E := conflicts F a b W
  have noRoot (P : Finset V) (h : P ∈ E) : a ∉ P := by
    intro ha
    have haW := (mem_powersetCard.mp (mem_filter.mp h).1).1 ha
    exact (outside a haW).1 rfl
  have inject : Set.InjOn (insert a) E := by
    intro P hP Q hQ eq
    have same := congrArg (fun U : Finset V => U.erase a) eq
    simpa [noRoot P hP, noRoot Q hQ] using same
  have sub : E.image (insert a) ⊆ stripped F a b := by
    intro T hT
    obtain ⟨P, hP, rfl⟩ := mem_image.mp hT
    exact (mem_filter.mp hP).2.1
  have trim := card_sdiff_add_card_eq_card sub
  rw [card_image_of_injOn inject] at trim
  have size := restoreCard (cutBase F a b W) a b W (missingAfterCut F a b W) outside
  have split := stripCard F a b
  change (cutBase F a b W).card + (conflicts F a b W).card = (stripped F a b).card at trim
  change (retune F a b W).card = _ at size
  omega

theorem retuneCodegree (F : Finset (Finset V)) (a b : V) (W : Finset V)
    (outside : ∀ v ∈ W, v ≠ a ∧ v ≠ b) :
    (coedges (retune F a b W) a b).card = W.card := by
  have eq : coedges (retune F a b W) a b = star a b W := by
    ext T
    constructor
    · intro h
      obtain ⟨e, ha, hb⟩ := mem_filter.mp h
      rcases mem_union.mp e with old | new
      · exact (missingAfterCut F a b W T old ha hb).elim
      · exact new
    · intro h
      have e := mem_union_right (cutBase F a b W) h
      obtain ⟨x, _, rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨e, by simp [triple], by simp [triple]⟩
  rw [eq]
  have none : missing (∅ : Finset (Finset V)) a b := by
    intro T h
    simp at h
  simpa [restore] using restoreCard (∅ : Finset (Finset V)) a b W none outside

/-- Every prescribed-codegree upper bound forces sufficiently many conflict
pairs in each proposed replacement neighbourhood. -/
theorem conflictsFromCap (F : Finset (Finset V)) (a b : V) (W : Finset V)
    (ab : a ≠ b) (outside : ∀ v ∈ W, v ≠ a ∧ v ≠ b)
    (u : F.IsUniform 3) (safe : ¬F.ContainsCompleteHypergraph 3 4) (cap : Nat)
    (upper : ∀ G : Finset (Finset V), G.IsUniform 3 →
      ¬G.ContainsCompleteHypergraph 3 4 → (coedges G a b).card = W.card → G.card ≤ cap) :
    F.card + W.card ≤ cap + (coedges F a b).card + (conflicts F a b W).card := by
  have hi := upper _ (retuneUniform F a b W ab outside u) (retuneSafe F a b W ab safe)
    (retuneCodegree F a b W outside)
  have eq := retuneCard F a b W outside
  omega

#print axioms independentAfterCut
#print axioms missingAfterCut
#print axioms retuneSafe
#print axioms retuneUniform
#print axioms retuneCard
#print axioms retuneCodegree
#print axioms conflictsFromCap

end FleetHelpers.PairStarRepair
