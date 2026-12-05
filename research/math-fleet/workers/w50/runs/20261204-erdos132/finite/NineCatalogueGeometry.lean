import NineCatalogueCounts
import PatternMultiplicity

namespace Erdos132.NineCatalogueGeometry

open Finset Erdos132.PlanarGram Erdos132.Coverage
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

local notation "N" => Fin 9
local notation "C" => Fin 4

/-- Realizing any retained model numbers all four ordinary distances and
identifies their unordered multiplicities and individual vertex degrees. -/
theorem enumerate (A : Finset Plane) (p : N ≃ A) (m : C) (x : C → ℝ)
    (injective : Function.Injective x)
    (edge : ∀ i j, i < j → sqDist (p i).val (p j).val = x (packed 9 (NineCatalogueCounts.code m) i j)) :
    ∃ d : C → ℝ, Function.Injective d ∧
      (∀ r, d r ∈ A.offDiag.image (fun t => dist t.1 t.2)) ∧
      (∀ r, pairMultiplicity A (d r) = NineCatalogueCounts.multiplicity m r) ∧
      ∀ i r, (A.filter (fun w => dist (p i).val w = d r)).card = NineCatalogueCounts.rowDegree m i r := by
  classical
  have witness (r : C) : ∃ d : ℝ, d ∈ A.offDiag.image (fun t => dist t.1 t.2) ∧
      0 < d ∧ d^2 = x r := by
    obtain ⟨i,j,ij,h⟩ := NineCatalogueCounts.representatives m r
    have point_inj : Function.Injective (fun k : N => (p k).val) :=
      Subtype.val_injective.comp p.injective
    refine ⟨dist (p i).val (p j).val, mem_image.mpr ?_, dist_pos.mpr (point_inj.ne ij.ne), ?_⟩
    · exact ⟨((p i).val,(p j).val), mem_offDiag.mpr ⟨(p i).property,(p j).property,point_inj.ne ij.ne⟩,rfl⟩
    · exact (edge i j ij).trans (congrArg x h)
  choose d mem pos value using witness
  refine ⟨d, ?_, mem, ?_, ?_⟩
  · intro r s equal
    apply injective
    rw [← value r, ← value s, equal]
  · intro r
    refine (PatternMultiplicity.pair_count A p (packed 9 (NineCatalogueCounts.code m))
      x injective edge (pos r).le (value r)).trans ?_
    unfold NineCatalogueCounts.multiplicity
    apply congrArg (fun t : Nat => t / 2)
    apply Fintype.card_congr
    apply Equiv.subtypeEquivRight
    intro t
    simp only [NineCatalogueCounts.label, PatternRestriction.label, lower, upper, min_def, max_def]
  · intro i r
    refine (PatternMultiplicity.row_count A p (packed 9 (NineCatalogueCounts.code m))
      x injective edge i (pos r) (value r)).trans ?_
    unfold NineCatalogueCounts.rowDegree
    apply Fintype.card_congr
    apply Equiv.subtypeEquivRight
    intro j
    simp only [NineCatalogueCounts.label, PatternRestriction.label, lower, upper, min_def, max_def]

/-- Every nine-site realization of one of the four retained models has at
least three rare distances under the canonical multiplicity convention. -/
theorem three_rare (A : Finset Plane) (p : N ≃ A) (m : C) (x : C → ℝ)
    (injective : Function.Injective x)
    (edge : ∀ i j, i < j → sqDist (p i).val (p j).val = x (packed 9 (NineCatalogueCounts.code m) i j)) :
    3 ≤ (rareDistances A).card := by
  classical
  obtain ⟨d, di, used, counts, _⟩ := enumerate A p m x injective edge
  have cardA : A.card = 9 := by simpa using (Fintype.card_congr p).symm
  have light (r : C) (h : 0 < NineCatalogueCounts.multiplicity m r ∧
      NineCatalogueCounts.multiplicity m r ≤ 9) : d r ∈ rareDistances A :=
    mem_filter.mpr ⟨used r, by rw [counts, cardA]; exact ⟨Nat.succ_le_of_lt h.1, h.2⟩⟩
  obtain ⟨a,b,c,ab,ac,bc,ha,hb,hc⟩ := NineCatalogueCounts.three_light m
  let U : Finset C := {a,b,c}
  have size : U.card = 3 := by simp [U,ab,ac,bc]
  have sub : U.image d ⊆ rareDistances A := by
    intro z hz
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hz
    have one : r = a ∨ r = b ∨ r = c := by simpa [U] using hr
    rcases one with rfl | rfl | rfl
    · exact light _ ha
    · exact light _ hb
    · exact light _ hc
  have bound := card_le_card sub
  rwa [card_image_of_injective _ di, size] at bound

/-- The exact four-colour regularity hypothesis needed after deleting a
diameter endpoint of a ten-site counterexample. -/
theorem regular_if_small (A : Finset Plane) (p : N ≃ A) (m : C) (x : C → ℝ)
    (injective : Function.Injective x)
    (edge : ∀ i j, i < j → sqDist (p i).val (p j).val = x (packed 9 (NineCatalogueCounts.code m) i j))
    (few : (A.offDiag.image (fun t => dist t.1 t.2)).card ≤ 4) :
    (A.offDiag.image (fun t => dist t.1 t.2)).card = 4 ∧
    ((∀ u ∈ A.offDiag.image (fun t => dist t.1 t.2), pairMultiplicity A u ≤ 11) →
      ∀ z ∈ A, ∀ u ∈ A.offDiag.image (fun t => dist t.1 t.2),
        (A.filter (fun w => dist z w = u)).card = 2) := by
  classical
  obtain ⟨d, di, used, counts, rows⟩ := enumerate A p m x injective edge
  have sub : univ.image d ⊆ A.offDiag.image (fun t => dist t.1 t.2) := by
    intro z hz
    obtain ⟨r, _, rfl⟩ := mem_image.mp hz
    exact used r
  have size : (univ.image d).card = 4 := by rw [card_image_of_injective _ di]; simp
  have all_eq := eq_of_subset_of_card_le sub (few.trans size.ge)
  refine ⟨all_eq ▸ size, ?_⟩
  intro small z hz u hu
  have hu' : u ∈ univ.image d := all_eq.symm ▸ hu
  obtain ⟨r, _, rfl⟩ := mem_image.mp hu'
  let i := p.symm ⟨z,hz⟩
  have at_z : (p i).val = z := congrArg Subtype.val (p.apply_symm_apply ⟨z,hz⟩)
  have cap (c : C) : NineCatalogueCounts.multiplicity m c ≤ 11 := by
    rw [← counts c]
    exact small (d c) (used c)
  rw [← at_z, rows]
  exact NineCatalogueCounts.regular_if_small m cap i r

end Erdos132.NineCatalogueGeometry

#print axioms Erdos132.NineCatalogueGeometry.enumerate
#print axioms Erdos132.NineCatalogueGeometry.three_rare
#print axioms Erdos132.NineCatalogueGeometry.regular_if_small
