module

public import DiameterCount
public import CollinearRare
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section
namespace Erdos132.CongruenceDiameter

open Finset Erdos132.DiameterArc
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

/-- A maximum distance across disjoint classes is globally rare if each edge
of this particular length has both endpoints in a common class. -/
theorem class_diameter_bound {ι : Type*} (A : Finset Plane) (tag : Plane → ι)
    (d : ℝ) (pos : 0 < d)
    (upper : ∀ x ∈ A, ∀ y ∈ A, tag x = tag y → dist x y ≤ d)
    (internal : ∀ x ∈ A, ∀ y ∈ A, dist x y = d → tag x = tag y) :
    pairMultiplicity A d ≤ A.card := by
  classical
  let C (i : ι) := A.filter (fun x => tag x = i)
  let I := A.image tag
  let E := A.offDiag.filter (fun p => dist p.1 p.2 = d)
  have bound (i : ι) :
      (E.filter (fun e => tag e.1 = i)).card ≤ 2 * (C i).card := by
    let F := (C i).offDiag.filter (fun e => dist e.1 e.2 = d)
    have incl : E.filter (fun e => tag e.1 = i) ⊆ F := by
      rintro ⟨x,y⟩ h
      obtain ⟨hE,hi⟩ := mem_filter.mp h
      obtain ⟨hA,hd⟩ := mem_filter.mp hE
      obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hA
      have htag := internal x hx y hy hd
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_filter.mpr ⟨hx,hi⟩,
        mem_filter.mpr ⟨hy,htag.symm.trans hi⟩,hne⟩,hd⟩
    apply (card_le_card incl).trans
    apply diameter_edges (C i) d pos
    intro x hx y hy
    obtain ⟨xA,xi⟩ := mem_filter.mp hx
    obtain ⟨yA,yi⟩ := mem_filter.mp hy
    exact upper x xA y yA (xi.trans yi.symm)
  have classes : A.card = ∑ i ∈ I, (C i).card := card_eq_sum_card_image tag A
  have total : E.card ≤ 2 * A.card := calc
    E.card = ∑ i ∈ I, (E.filter (fun e => tag e.1 = i)).card :=
      card_eq_sum_card_fiberwise (fun e he =>
        mem_image_of_mem tag (mem_offDiag.mp (mem_filter.mp he).1).1)
    _ ≤ ∑ i ∈ I, 2 * (C i).card := sum_le_sum (fun i _ => bound i)
    _ = 2 * ∑ i ∈ I, (C i).card := by rw [mul_sum]
    _ = 2 * A.card := by rw [← classes]
  exact Nat.div_le_of_le_mul total

/-- Any congruence that detects a property of the realized distance and
identifies two sites supplies a rare length with that property. -/
theorem exists_rare_of_collision {ι : Type*} (A : Finset Plane) (tag : Plane → ι)
    (good : ℝ → Prop)
    (detect : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (good (dist x y) ↔ tag x = tag y))
    (collision : ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ tag x = tag y) :
    ∃ d ∈ rareDistances A, good d := by
  classical
  let J := A.offDiag.image (fun p => dist p.1 p.2)
  let S := J.filter good
  obtain ⟨u,hu,v,hv,hne,ht⟩ := collision
  have hS : S.Nonempty := ⟨dist u v,mem_filter.mpr
    ⟨mem_image.mpr ⟨(u,v),mem_offDiag.mpr ⟨hu,hv,hne⟩,rfl⟩,
      (detect u hu v hv hne).mpr ht⟩⟩
  let d := S.max' hS
  have hd : d ∈ S := max'_mem S hS
  obtain ⟨hJ,hgood⟩ := mem_filter.mp hd
  obtain ⟨⟨a,b⟩,hab,heq⟩ := mem_image.mp hJ
  have pos : 0 < d := heq ▸ dist_pos.mpr (mem_offDiag.mp hab).2.2
  have upper (x : Plane) (hx : x ∈ A) (y : Plane) (hy : y ∈ A)
      (eqtag : tag x = tag y) : dist x y ≤ d := by
    by_cases eqxy : x = y
    · simpa [eqxy] using pos.le
    · apply le_max' S
      exact mem_filter.mpr ⟨mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,eqxy⟩,rfl⟩,
        (detect x hx y hy eqxy).mpr eqtag⟩
  have internal (x : Plane) (hx : x ∈ A) (y : Plane) (hy : y ∈ A)
      (eqd : dist x y = d) : tag x = tag y := by
    by_cases eqxy : x = y
    · rw [eqxy]
    · apply (detect x hx y hy eqxy).mp
      rwa [eqd]
  exact ⟨d,mem_filter.mpr ⟨(mem_filter.mp hd).1,
    Erdos132.CollinearRare.realized_pos (mem_filter.mp hd).1,
    class_diameter_bound A tag d pos upper internal⟩,hgood⟩

end Erdos132.CongruenceDiameter

#print axioms Erdos132.CongruenceDiameter.class_diameter_bound
#print axioms Erdos132.CongruenceDiameter.exists_rare_of_collision
