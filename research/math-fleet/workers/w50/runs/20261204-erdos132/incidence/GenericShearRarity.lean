import ShearPolynomials
import DisplacementRarity

namespace Erdos132.GenericShearRarity

open Finset Erdos132.ShearPolynomials
open OMA.S_erdos_132 (rareDistances pairMultiplicity)
open scoped Classical

noncomputable def deformed (A : Finset Plane) (t : ℝ) : Finset Plane := A.image (shear t)

noncomputable def exceptions (A : Finset Plane) : Finset ℝ :=
  bad (A.offDiag.image (fun e => e.1-e.2))

theorem preserves_card (A : Finset Plane) (t : ℝ) : (deformed A t).card=A.card :=
  Finset.card_image_of_injective _ (injective t)

theorem determines (A : Finset Plane) {t : ℝ} (good : t ∉ exceptions A) :
    DisplacementRarity.Determines (deformed A t) := by
  classical
  rintro ⟨x,y⟩ he ⟨u,v⟩ hh equal
  obtain ⟨xA,yA,xy⟩ := mem_offDiag.mp he
  obtain ⟨uA,vA,uv⟩ := mem_offDiag.mp hh
  change dist x y=dist u v at equal
  change x≠y at xy
  change u≠v at uv
  obtain ⟨a,ha,rfl⟩ := mem_image.mp xA
  obtain ⟨b,hb,rfl⟩ := mem_image.mp yA
  obtain ⟨c,hc,rfl⟩ := mem_image.mp uA
  obtain ⟨d,hd,rfl⟩ := mem_image.mp vA
  have off₁ : (a,b) ∈ A.offDiag := mem_offDiag.mpr ⟨ha,hb,fun h => xy (congrArg (shear t) h)⟩
  have off₂ : (c,d) ∈ A.offDiag := mem_offDiag.mpr ⟨hc,hd,fun h => uv (congrArg (shear t) h)⟩
  have same := (measured t a b).symm.trans ((congrArg (fun q : ℝ => q^2) equal).trans (measured t c d))
  have first : a-b ∈ A.offDiag.image (fun e => e.1-e.2) :=
    mem_image.mpr ⟨(a,b),off₁,rfl⟩
  have second : c-d ∈ A.offDiag.image (fun e => e.1-e.2) :=
    mem_image.mpr ⟨(c,d),off₂,rfl⟩
  rcases class_at good first second same with h | h
  · left
    change shear t a-shear t b=shear t c-shear t d
    rw [subtract,subtract,h]
  · right
    change shear t a-shear t b= -(shear t c-shear t d)
    rw [subtract,subtract,h,negate]

/-- After every shear outside a finite set, each physical distance occurs on
at most n−1 unordered edges, every realized distance is rare, and n−1
distinct distances occur. This applies to any original configuration. -/
theorem generic (A : Finset Plane) {t : ℝ} (good : t ∉ exceptions A) :
    (∀ d : ℝ, pairMultiplicity (deformed A t) d ≤ A.card-1) ∧
    rareDistances (deformed A t)=(deformed A t).offDiag.image (fun p => dist p.1 p.2) ∧
    A.card-1 ≤ (rareDistances (deformed A t)).card := by
  simpa only [preserves_card] using
    DisplacementRarity.signature (deformed A t) (determines A good)

/-- Every open interval contains a parameter whose shear has all three
conclusions of the generic theorem. -/
theorem in_every_interval (A : Finset Plane) {l r : ℝ} (order : l<r) :
    ∃ t ∈ Set.Ioo l r, (∀ d : ℝ, pairMultiplicity (deformed A t) d ≤ A.card-1) ∧
    rareDistances (deformed A t)=(deformed A t).offDiag.image (fun p => dist p.1 p.2) ∧
    A.card-1 ≤ (rareDistances (deformed A t)).card := by
  obtain ⟨t,inside,good⟩ := (Set.Ioo_infinite order).exists_notMem_finset (exceptions A)
  exact ⟨t,inside,generic A good⟩

end Erdos132.GenericShearRarity

#print axioms Erdos132.GenericShearRarity.preserves_card
#print axioms Erdos132.GenericShearRarity.determines
#print axioms Erdos132.GenericShearRarity.generic
#print axioms Erdos132.GenericShearRarity.in_every_interval
