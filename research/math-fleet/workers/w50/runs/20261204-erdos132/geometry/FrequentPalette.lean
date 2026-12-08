import MatchingPalette
import CongruenceDiameter

namespace Erdos132.FrequentPalette

open Finset Erdos132.PlanarGram
open OMA.S_erdos_132 (rareDistances pairMultiplicity)
open scoped Classical

/-- The maximum length on a selected nonempty set of ordered pairs occurs
on a rare edge whenever frequent lengths cannot leave the selected set
and its own maximal-length pairs satisfy the global diameter budget. -/
theorem max_on_relation (A : Finset Plane) (rel : Plane → Plane → Prop)
    (nonempty : ∃ x∈A, ∃ y∈A, x≠y ∧ rel x y)
    (coherent : ∀ a∈A, ∀ b∈A, a≠b → rel a b → ∀ x∈A, ∀ y∈A,
      A.card<pairMultiplicity A (dist a b) → dist x y=dist a b → rel x y)
    (budget : ∀ d : ℝ, 0<d →
      (∀ x∈A, ∀ y∈A, x≠y → rel x y → dist x y≤d) →
      (∀ x∈A, ∀ y∈A, dist x y=d → rel x y) → pairMultiplicity A d≤A.card) :
    ∃ a∈A, ∃ b∈A, a≠b ∧ rel a b ∧ dist a b∈rareDistances A ∧
       ∀ x∈A, ∀ y∈A, x≠y → rel x y → dist x y≤dist a b := by
  classical
  let E := A.offDiag.filter (fun e => rel e.1 e.2)
  let S := E.image (fun e => dist e.1 e.2)
  have incl (x : Plane) (hx : x∈A) (y : Plane) (hy : y∈A)
      (ne : x≠y) (h : rel x y) : dist x y∈S :=
    mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_offDiag.mpr ⟨hx,hy,ne⟩,h⟩,rfl⟩
  obtain ⟨u,hu,v,hv,uv,r⟩ := nonempty
  have existsS : S.Nonempty := ⟨dist u v,incl u hu v hv uv r⟩
  obtain ⟨⟨a,b⟩,hab,hm⟩ := mem_image.mp (max'_mem S existsS)
  change dist a b=S.max' existsS at hm
  obtain ⟨ha0,selected⟩ := mem_filter.mp hab
  obtain ⟨ha,hb,ne⟩ := mem_offDiag.mp ha0
  have upper (x : Plane) (hx : x∈A) (y : Plane) (hy : y∈A)
      (xy : x≠y) (edge : rel x y) : dist x y≤dist a b := by
    rw [hm]
    exact le_max' S _ (incl x hx y hy xy edge)
  have small : pairMultiplicity A (dist a b) ≤ A.card := by
    by_contra! many
    exact (not_le_of_gt many) (budget _ (dist_pos.mpr ne) upper
      (fun x hx y hy eq => coherent a ha b hb ne selected x hx y hy many eq))
  have hd : dist a b ∈ A.offDiag.image (fun e => dist e.1 e.2) :=
    mem_image.mpr ⟨(a,b),mem_offDiag.mpr ⟨ha,hb,ne⟩,rfl⟩
  exact ⟨a,ha,b,hb,ne,selected,mem_filter.mpr ⟨hd,CollinearRare.realized_pos hd,small⟩,upper⟩

/-- A represented sum of zero in an elementary binary group. The tags may
be arbitrary here because zero is recognized by equality of the two tags. -/
theorem within {κ : Type*} (A : Finset Plane) (tag : Plane→κ)
    (realized : ∃ x∈A, ∃ y∈A, x≠y ∧ tag x=tag y)
    (coherent : ∀ a∈A, ∀ b∈A, a≠b → tag a=tag b → ∀ x∈A, ∀ y∈A,
      A.card<pairMultiplicity A (dist a b) → dist x y=dist a b → tag x=tag y) :
    ∃ a∈A, ∃ b∈A, a≠b ∧ tag a=tag b ∧ dist a b∈rareDistances A := by
  obtain ⟨a,ha,b,hb,ne,eq,rare,_⟩ := max_on_relation A (fun x y => tag x=tag y)
    realized coherent (by
      intro d pos upper same
      apply CongruenceDiameter.class_diameter_bound A tag d pos _ same
      intro x hx y hy e
      by_cases xy : x=y
      · simpa [xy] using pos.le
      · exact upper x hx y hy xy e)
  exact ⟨a,ha,b,hb,ne,eq,rare⟩

/-- A nonzero sum in an elementary binary group is translation by a
fixed-point-free involution of tags. Every such realized sum has a rare edge. -/
theorem across {κ : Type*} [LinearOrder κ] (A : Finset Plane)
    (tag : Plane→κ) (f : κ→κ) (twice : Function.Involutive f) (moves : ∀ t, f t≠t)
    (realized : ∃ x∈A, ∃ y∈A, x≠y ∧ tag y=f (tag x))
    (coherent : ∀ a∈A, ∀ b∈A, a≠b → tag b=f (tag a) → ∀ x∈A, ∀ y∈A,
      A.card<pairMultiplicity A (dist a b) → dist x y=dist a b → tag y=f (tag x)) :
    ∃ a∈A, ∃ b∈A, a≠b ∧ tag b=f (tag a) ∧ dist a b∈rareDistances A := by
  obtain ⟨a,ha,b,hb,ne,eq,rare,_⟩ := max_on_relation A (fun x y => tag y=f (tag x))
    realized coherent (by
      intro d pos upper same
      let group (x : Plane) := min (tag x) (f (tag x))
      let bit (x : Plane) := decide (tag x<f (tag x))
      have code (x y : Plane) : tag y=f (tag x) ↔ group x=group y ∧ bit x≠bit y :=
        MatchingPalette.orbit_code f twice moves (tag x) (tag y)
      apply DyadicRare.block_bound A group bit d pos
      · intro x hx y hy g k
        exact upper x hx y hy (fun eq => k (congrArg bit eq)) ((code x y).mpr ⟨g,k⟩)
      · intro x hx y hy eq
        exact (code x y).mp (same x hx y hy eq))
  exact ⟨a,ha,b,hb,ne,eq,rare⟩

#print axioms max_on_relation
#print axioms within
#print axioms across
end Erdos132.FrequentPalette
