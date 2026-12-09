import PhysicalCatalogueTransport
import PaletteEncoding
import PaletteRefinement

namespace Erdos132.PhysicalOnePointExtension

open Erdos132.PlanarGram Erdos132.PatternRestriction
open Erdos132.PhysicalCatalogueTransport
open scoped Classical

def joined {n k b : Nat} (positive : 0 < b) (bound : k ≤ b)
    (core : Colouring n k) (spokes : Fin n → Fin b) (i j : Fin (n + 1)) : Fin b :=
  if first : i.val < n then
    if second : j.val < n then
      Fin.castLE bound (core ⟨i.val, first⟩ ⟨j.val, second⟩)
    else spokes ⟨i.val, first⟩
  else if second : j.val < n then spokes ⟨j.val, second⟩
  else ⟨0, positive⟩

/-- An indexed core extends to one more ambient site while keeping its color names
as the initial labels of the larger shared palette. -/
theorem exists_extension {n k b : Nat} (positive : 0 < b) (bound : k ≤ b)
    (board : Finset Plane) (core : Colouring n k) (large : n < board.card)
    (few : (board.offDiag.image (fun pair => dist pair.1 pair.2)).card ≤ b)
    (actual : Contains board core) :
    ∃ spokes : Fin n → Fin b, Contains board (joined positive bound core spokes) := by
  classical
  obtain ⟨p, x, distinct_sites, distinct_core, inside, core_measured⟩ := actual
  let old : Finset Plane := Finset.univ.image p
  have old_count : old.card = n := by
    rw [Finset.card_image_of_injective _ distinct_sites]
    simp
  have exists_extra : ∃ extra, extra ∈ board ∧ extra ∉ old := by
    by_contra absent
    push_neg at absent
    have smaller : board.card ≤ old.card :=
      Finset.card_le_card (fun point member => absent point member)
    rw [old_count] at smaller
    omega
  obtain ⟨extra, extra_inside, extra_new⟩ := exists_extra
  have apart (i : Fin n) : p i ≠ extra := by
    intro equal
    exact extra_new (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, equal⟩)
  obtain ⟨_, values, _, distinct_values, _, all_values⟩ :=
    PaletteEncoding.exists_encoding board rfl positive few
  have covered (u v : Plane) (hu : u ∈ board) (hv : v ∈ board) (different : u ≠ v) :
      ∃ color : Fin b, sqDist u v = values color := by
    exact all_values (dist u v) (Finset.mem_image.mpr
      ⟨(u, v), Finset.mem_offDiag.mpr ⟨hu, hv, different⟩, rfl⟩)
  let old_colours (i j : Fin n) : Fin b :=
    if different : i ≠ j then
      Classical.choose (covered (p i) (p j) (inside i) (inside j)
        (distinct_sites.ne different))
    else ⟨0, positive⟩
  have old_measured (i j : Fin n) (ordered : i < j) :
      sqDist (p i) (p j) = values (old_colours i j) := by
    dsimp only [old_colours]
    rw [dif_pos ordered.ne]
    exact Classical.choose_spec (covered (p i) (p j) (inside i) (inside j)
      (distinct_sites.ne ordered.ne))
  obtain ⟨embedding, identity⟩ := PaletteRefinement.exists_embedding core old_colours bound
    p x values distinct_core distinct_values core_measured old_measured
  obtain ⟨permutation, standard⟩ :=
    PaletteRefinement.exists_standardizing_permutation bound embedding.colour
  let normalized (color : Fin b) : ℝ := values (permutation.symm color)
  have normalized_injective : Function.Injective normalized :=
    distinct_values.comp permutation.symm.injective
  have normalized_old (color : Fin k) :
      normalized (Fin.castLE bound color) = values (embedding.colour color) := by
    change values (permutation.symm (Fin.castLE bound color)) =
      values (embedding.colour color)
    rw [← standard color, Equiv.symm_apply_apply]
  have named_old (i j : Fin n) (ordered : i < j) :
      sqDist (p i) (p j) = normalized (Fin.castLE bound (core i j)) := by
    have edge := embedding.edges i j ordered.ne
    rw [identity] at edge
    change label old_colours i j = embedding.colour (label core i j) at edge
    have colors : old_colours i j = embedding.colour (core i j) := by
      simpa only [label, min_eq_left ordered.le, max_eq_right ordered.le] using edge
    rw [normalized_old, old_measured i j ordered, colors]
  let spokes (i : Fin n) : Fin b :=
    permutation (Classical.choose (covered (p i) extra (inside i) extra_inside (apart i)))
  have named_spoke (i : Fin n) : sqDist (p i) extra = normalized (spokes i) := by
    dsimp only [normalized, spokes]
    rw [Equiv.symm_apply_apply]
    exact Classical.choose_spec (covered (p i) extra (inside i) extra_inside (apart i))
  let points (i : Fin (n + 1)) : Plane :=
    if old_site : i.val < n then p ⟨i.val, old_site⟩ else extra
  have points_injective : Function.Injective points := by
    intro i j equal
    by_cases first : i.val < n
    · by_cases second : j.val < n
      · have old_equal : p ⟨i.val, first⟩ = p ⟨j.val, second⟩ := by
          simpa only [points, dif_pos first, dif_pos second] using equal
        exact Fin.ext (congrArg Fin.val (distinct_sites old_equal))
      · have collision : p ⟨i.val, first⟩ = extra := by
          simpa only [points, dif_pos first, dif_neg second] using equal
        exact (apart _ collision).elim
    · by_cases second : j.val < n
      · have collision : p ⟨j.val, second⟩ = extra := by
          simpa only [points, dif_neg first, dif_pos second] using equal.symm
        exact (apart _ collision).elim
      · apply Fin.ext
        have first_bound := i.isLt
        have second_bound := j.isLt
        omega
  have points_inside (i : Fin (n + 1)) : points i ∈ board := by
    by_cases old_site : i.val < n
    · simpa only [points, dif_pos old_site] using inside ⟨i.val, old_site⟩
    · simpa only [points, dif_neg old_site] using extra_inside
  refine ⟨spokes, points, normalized, points_injective, normalized_injective, points_inside, ?_⟩
  intro i j ordered
  have first : i.val < n := by
    have second_bound := j.isLt
    have smaller : i.val < j.val := ordered
    omega
  by_cases second : j.val < n
  · have old_order : (⟨i.val, first⟩ : Fin n) < ⟨j.val, second⟩ := ordered
    simpa only [points, joined, dif_pos first, dif_pos second] using
      named_old ⟨i.val, first⟩ ⟨j.val, second⟩ old_order
  · simpa only [points, joined, dif_pos first, dif_neg second] using
      named_spoke ⟨i.val, first⟩

end Erdos132.PhysicalOnePointExtension

#print axioms Erdos132.PhysicalOnePointExtension.exists_extension
