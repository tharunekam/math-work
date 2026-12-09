import Mathlib
import PatternRestriction

namespace Erdos132.PaletteRefinement

open Finset
open Erdos132.PlanarGram
open Erdos132.PatternRestriction

private theorem extend_partial {a b : ℕ} (size_bound : a ≤ b)
    (S : Finset (Fin a)) (prescribed : S ↪ Fin b) :
    ∃ total : Fin a ↪ Fin b, ∀ r (member : r ∈ S), total r = prescribed ⟨r, member⟩ := by
  classical
  let T : Finset (Fin b) := Finset.univ.map prescribed
  let sourceRest : Finset (Fin a) := Finset.univ \ S
  let targetRest : Finset (Fin b) := Finset.univ \ T
  have same_size : T.card = S.card := by
    simp only [T, Finset.card_map, Finset.card_univ, Fintype.card_coe]
  have remaining_size : sourceRest.card ≤ targetRest.card := by
    dsimp only [sourceRest, targetRest]
    rw [Finset.card_univ_sdiff, Finset.card_univ_sdiff, same_size]
    simp only [Fintype.card_fin]
    omega
  let lift : Fin sourceRest.card ↪ Fin targetRest.card :=
    ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt remaining_size⟩, by
      intro i j equal
      apply Fin.ext
      exact congrArg Fin.val equal⟩
  let fill : sourceRest ↪ targetRest :=
    sourceRest.equivFin.toEmbedding.trans
      (lift.trans targetRest.equivFin.symm.toEmbedding)
  let total (r : Fin a) : Fin b :=
    if member : r ∈ S then prescribed ⟨r, member⟩
    else (fill ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, member⟩⟩).val
  have agrees (r : Fin a) (member : r ∈ S) : total r = prescribed ⟨r, member⟩ := by
    simp only [total, dif_pos member]
  have inside (r : Fin a) (member : r ∈ S) : total r ∈ T := by
    rw [agrees r member]
    exact Finset.mem_map.mpr ⟨⟨r, member⟩, Finset.mem_univ _, rfl⟩
  have outside (r : Fin a) (member : r ∉ S) : total r ∉ T := by
    dsimp only [total]
    rw [dif_neg member]
    exact (Finset.mem_sdiff.mp
      (fill ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, member⟩⟩).property).2
  have injective : Function.Injective total := by
    intro i j equal
    by_cases first : i ∈ S
    · by_cases second : j ∈ S
      · have partial_equal : prescribed ⟨i, first⟩ = prescribed ⟨j, second⟩ := by
          simpa only [total, dif_pos first, dif_pos second] using equal
        exact congrArg Subtype.val (prescribed.injective partial_equal)
      · exact (outside j second (equal ▸ inside i first)).elim
    · by_cases second : j ∈ S
      · exact (outside i first (equal.symm ▸ inside j second)).elim
      · have fill_equal :
            fill ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, first⟩⟩ =
              fill ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, second⟩⟩ := by
          apply Subtype.ext
          simpa only [total, dif_neg first, dif_neg second] using equal
        exact congrArg Subtype.val (fill.injective fill_equal)
  exact ⟨⟨total, injective⟩, agrees⟩

private theorem measured_label {n k : ℕ} (c : Colouring n k)
    (p : Fin n → Plane) (x : Fin k → ℝ)
    (measured : ∀ i j, i < j → sqDist (p i) (p j) = x (c i j))
    (i j : Fin n) (distinct : i ≠ j) :
    sqDist (p i) (p j) = x (label c i j) := by
  have value := PatternSoundness.realizes_table p c x measured i j
  change sqDist (p i) (p j) = (if i = j then 0 else x (label c i j)) at value
  simpa only [if_neg distinct] using value

/-- Two injective palettes measuring the same upper edges have a colour
embedding with the identity site map. The unused palette entries are free. -/
theorem exists_embedding {n a b : ℕ} (c : Colouring n a) (d : Colouring n b)
    (size_bound : a ≤ b) (p : Fin n → Plane) (x : Fin a → ℝ) (y : Fin b → ℝ)
    (x_injective : Function.Injective x) (y_injective : Function.Injective y)
    (c_measured : ∀ i j, i < j → sqDist (p i) (p j) = x (c i j))
    (d_measured : ∀ i j, i < j → sqDist (p i) (p j) = y (d i j)) :
    ∃ e : Embedding c d, e.site = Function.Embedding.refl (Fin n) := by
  classical
  let used : Finset (Fin a) :=
    (Finset.univ : Finset (Fin n)).offDiag.image (fun pair => label c pair.1 pair.2)
  have represented (r : used) : ∃ s : Fin b, y s = x r.val := by
    obtain ⟨⟨i, j⟩, pair_member, colour_equal⟩ := Finset.mem_image.mp r.property
    have distinct : i ≠ j := (Finset.mem_offDiag.mp pair_member).2.2
    refine ⟨label d i j, ?_⟩
    calc
      y (label d i j) = sqDist (p i) (p j) :=
        (measured_label d p y d_measured i j distinct).symm
      _ = x (label c i j) := measured_label c p x c_measured i j distinct
      _ = x r.val := congrArg x colour_equal
  let chosen (r : used) : Fin b := Classical.choose (represented r)
  have chosen_value (r : used) : y (chosen r) = x r.val :=
    Classical.choose_spec (represented r)
  have chosen_injective : Function.Injective chosen := by
    intro r s equal
    apply Subtype.ext
    apply x_injective
    exact (chosen_value r).symm.trans ((congrArg y equal).trans (chosen_value s))
  let prescribed : used ↪ Fin b := ⟨chosen, chosen_injective⟩
  obtain ⟨colours, agrees⟩ := extend_partial size_bound used prescribed
  let e : Embedding c d :=
    { site := Function.Embedding.refl (Fin n)
      colour := colours
      edges := by
        intro i j distinct
        change label d i j = colours (label c i j)
        have member : label c i j ∈ used :=
          Finset.mem_image.mpr ⟨(i, j),
            Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, distinct⟩, rfl⟩
        apply y_injective
        calc
          y (label d i j) = sqDist (p i) (p j) :=
            (measured_label d p y d_measured i j distinct).symm
          _ = x (label c i j) := measured_label c p x c_measured i j distinct
          _ = y (prescribed ⟨label c i j, member⟩) :=
            (chosen_value ⟨label c i j, member⟩).symm
          _ = y (colours (label c i j)) := congrArg y (agrees _ member).symm }
  exact ⟨e, rfl⟩

/-- An embedding between equal-size site sets can be read in the target order
using the inverse site permutation. -/
theorem reindex {n a b : ℕ} {c : Colouring n a} {d : Colouring n b}
    (e : Embedding c d) :
    ∃ permutation : Equiv.Perm (Fin n),
      ∀ i j, i ≠ j → label d i j = e.colour (label c (permutation i) (permutation j)) := by
  let sites : Equiv.Perm (Fin n) := Equiv.ofBijective e.site
    ⟨e.site.injective, Finite.surjective_of_injective e.site.injective⟩
  refine ⟨sites.symm, ?_⟩
  intro i j distinct
  have edge := e.edges (sites.symm i) (sites.symm j) (sites.symm.injective.ne distinct)
  change label d (sites (sites.symm i)) (sites (sites.symm j)) =
    e.colour (label c (sites.symm i) (sites.symm j)) at edge
  simpa only [Equiv.apply_symm_apply] using edge


/-- Every finite color injection can be sent to the initial target labels
by a permutation of the full target palette. -/
theorem exists_standardizing_permutation {a b : ℕ} (size_bound : a ≤ b)
    (e : Fin a ↪ Fin b) :
    ∃ permutation : Equiv.Perm (Fin b),
      ∀ i, permutation (e i) = Fin.castLE size_bound i := by
  classical
  let used : Finset (Fin b) := Finset.univ.map e
  have represented (r : used) : ∃ i : Fin a, e i = r.val := by
    obtain ⟨i, _, equal⟩ := Finset.mem_map.mp r.property
    exact ⟨i, equal⟩
  let inverse (r : used) : Fin a := Classical.choose (represented r)
  have inverse_value (r : used) : e (inverse r) = r.val :=
    Classical.choose_spec (represented r)
  have inverse_injective : Function.Injective inverse := by
    intro r s equal
    apply Subtype.ext
    exact (inverse_value r).symm.trans ((congrArg e equal).trans (inverse_value s))
  let prescribed : used ↪ Fin b :=
    ⟨fun r => Fin.castLE size_bound (inverse r),
      (Fin.castLE_injective size_bound).comp inverse_injective⟩
  obtain ⟨total, agrees⟩ := extend_partial (Nat.le_refl b) used prescribed
  let permutation : Equiv.Perm (Fin b) := Equiv.ofBijective total
    ⟨total.injective, Finite.surjective_of_injective total.injective⟩
  refine ⟨permutation, ?_⟩
  intro i
  have member : e i ∈ used :=
    Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have inverse_eq : inverse ⟨e i, member⟩ = i :=
    e.injective (inverse_value ⟨e i, member⟩)
  change total (e i) = Fin.castLE size_bound i
  rw [agrees (e i) member]
  change Fin.castLE size_bound (inverse ⟨e i, member⟩) = Fin.castLE size_bound i
  rw [inverse_eq]

end Erdos132.PaletteRefinement

#print axioms Erdos132.PaletteRefinement.exists_embedding
#print axioms Erdos132.PaletteRefinement.reindex

#print axioms Erdos132.PaletteRefinement.exists_standardizing_permutation
