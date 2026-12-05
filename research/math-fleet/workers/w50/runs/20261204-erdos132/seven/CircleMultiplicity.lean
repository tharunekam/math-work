import CircleIncidence
import CollinearRare

namespace Erdos132.CircleMultiplicity
open Finset EuclideanGeometry Erdos132.CircleIncidence
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

/-- Every chord length of a finite planar circle has at most two partners
at each site and hence at most as many unordered pairs as sites. -/
theorem multiplicity_le_card (A : Finset Plane) (C : Sphere Plane)
    (onC : ∀ x ∈ A, x ∈ C) (d : ℝ) : pairMultiplicity A d ≤ A.card := by
  classical
  let E := A.offDiag.filter (fun p => dist p.1 p.2=d)
  by_cases hsmall : A.card ≤ 1
  · have empty : A.offDiag = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp hp
      exact hxy (card_le_one.mp hsmall _ hx _ hy)
    simp [pairMultiplicity, empty]
  have away (x : Plane) (hx : x ∈ A) : x ≠ C.center := by
    intro he
    have zero : C.radius = 0 := by simpa only [he, dist_self] using (mem_sphere.mp (onC x hx)).symm
    have unique (y : Plane) (hy : y ∈ A) : y = C.center :=
      dist_eq_zero.mp ((mem_sphere.mp (onC y hy)).trans zero)
    exact hsmall (card_le_one.mpr (fun _ ha _ hb => (unique _ ha).trans (unique _ hb).symm))
  have pairs : E.card ≤ 2*A.card := calc
    E.card = ∑ x ∈ A, (E.filter (fun p => p.1=x)).card :=
      card_eq_sum_card_fiberwise (f := Prod.fst)
        (fun p hp => (mem_offDiag.mp (mem_filter.mp hp).1).1)
    _ ≤ ∑ _ ∈ A, 2 := by
      apply sum_le_sum
      intro x hx
      let D : Sphere Plane := ⟨x,d⟩
      have ne : C ≠ D := fun h => away x hx (congrArg Sphere.center h).symm
      apply le_trans _ (overlap_le_two A ne)
      apply card_le_card_of_injOn Prod.snd
      · intro p hp
        obtain ⟨he,hx'⟩ := mem_filter.mp hp
        obtain ⟨hpA,hd⟩ := mem_filter.mp he
        have hy := (mem_offDiag.mp hpA).2.1
        have hyD : p.2 ∈ D := by
          change dist p.2 x = d
          rw [← hx',dist_comm]
          exact hd
        exact mem_inter.mpr ⟨mem_filter.mpr ⟨hy,onC _ hy⟩,mem_filter.mpr ⟨hy,hyD⟩⟩
      · intro p hp q hq h
        exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) h
    _ = 2*A.card := by simp [Nat.mul_comm]
  exact Nat.div_le_of_le_mul pairs

/-- All positive distances in a concyclic planar configuration are rare. -/
theorem rare_eq_realized (A : Finset Plane) (C : Sphere Plane) (onC : ∀ p ∈ A, p ∈ C) :
    rareDistances A = A.offDiag.image (fun p => dist p.1 p.2) := by
  classical
  apply Subset.antisymm (filter_subset _ _)
  intro d hd
  exact mem_filter.mpr ⟨hd,Erdos132.CollinearRare.realized_pos hd,multiplicity_le_card A C onC d⟩

end Erdos132.CircleMultiplicity

#print axioms Erdos132.CircleMultiplicity.multiplicity_le_card
#print axioms Erdos132.CircleMultiplicity.rare_eq_realized
