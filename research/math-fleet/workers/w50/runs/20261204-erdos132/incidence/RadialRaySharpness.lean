import RadialPaletteOverlap

namespace Erdos132.RadialRaySharpness

open Finset Erdos132.RotationRadialPalettes
open Erdos132.GenericRotationSpectrum (signature signatures cross exceptional exact_card)
open scoped Classical ComplexConjugate

/-- Place one site of the complex plane at each real coordinate of a palette. -/
noncomputable def ray (P : Finset ℝ) : Finset ℂ := P.image (fun r : ℝ => (r:ℂ))

theorem levels_ray (P : Finset ℝ) (positive : ∀ r∈P,0≤r) : levels (ray P)=P := by
  ext r
  constructor
  · intro member
    obtain ⟨z,inside,rfl⟩ := mem_image.mp member
    obtain ⟨t,ht,rfl⟩ := mem_image.mp inside
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (positive t ht)] using ht
  · intro member
    apply mem_image.mpr
    refine ⟨(r:ℂ),mem_image_of_mem (fun t : ℝ => (t:ℂ)) member,?_⟩
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (positive r member)]

private noncomputable def rayInvariant (s : ℝ × ℝ) : ℝ × ℂ := (s.1^2-2*s.2,(s.2:ℂ))

private theorem ray_signature (a b : ℝ) :
    signature ((a:ℂ),(b:ℂ))=rayInvariant (sumProduct (a,b)) := by
  apply Prod.ext
  · change ‖(a:ℂ)‖^2+‖(b:ℂ)‖^2=(a+b)^2-2*(a*b)
    simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]
    ring
  · change (b:ℂ)*conj (a:ℂ)=((a*b:ℝ):ℂ)
    simp [mul_comm]

private theorem ray_image (P Q : Finset ℝ) :
    signatures (ray P) (ray Q)=((P ×ˢ Q).image sumProduct).image rayInvariant := by
  ext v
  constructor
  · intro h
    obtain ⟨⟨z,w⟩,edge,rfl⟩ := mem_image.mp h
    obtain ⟨zm,wm⟩ := mem_product.mp edge
    obtain ⟨a,ap,rfl⟩ := mem_image.mp zm
    obtain ⟨b,bq,rfl⟩ := mem_image.mp wm
    exact mem_image.mpr ⟨sumProduct (a,b),mem_image_of_mem sumProduct (mem_product.mpr ⟨ap,bq⟩),
      (ray_signature a b).symm⟩
  · intro h
    obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    obtain ⟨⟨a,b⟩,edge,rfl⟩ := mem_image.mp hs
    obtain ⟨ap,bq⟩ := mem_product.mp edge
    exact mem_image.mpr ⟨((a:ℂ),(b:ℂ)),mem_product.mpr ⟨mem_image_of_mem _ ap,mem_image_of_mem _ bq⟩,
      ray_signature a b⟩

/-- For every two prescribed nonnegative radial palettes, the sets with these
coordinates on one ray attain the exact overlap-corrected signature bound. -/
theorem attained (P Q : Finset ℝ) (posP : ∀ r∈P,0≤r) (posQ : ∀ s∈Q,0≤s) :
    (signatures (ray P) (ray Q)).card+(P∩Q).card.choose 2=P.card*Q.card := by
  have lower := radial_card (ray P) (ray Q)
  rw [levels_ray P posP,levels_ray Q posQ] at lower
  have upper : (signatures (ray P) (ray Q)).card≤((P ×ˢ Q).image sumProduct).card := by
    rw [ray_image]
    exact card_image_le
  rw [le_antisymm upper lower]
  exact palette_card_exact P Q

/-- Ordinary cross distances already attain the radial lower estimate for all
generic relative rotations of these explicit ray templates. -/
theorem exact_cross (P Q : Finset ℝ) (posP : ∀ r∈P,0≤r) (posQ : ∀ s∈Q,0≤s)
    {u : ℂ} (unit : ‖u‖=1) (outside : u∉exceptional (signatures (ray P) (ray Q))) :
    (cross (ray P) (ray Q) u).card+(P∩Q).card.choose 2=P.card*Q.card := by
  rw [exact_card (ray P) (ray Q) unit outside]
  exact attained P Q posP posQ

end Erdos132.RadialRaySharpness

#print axioms Erdos132.RadialRaySharpness.levels_ray
#print axioms Erdos132.RadialRaySharpness.attained
#print axioms Erdos132.RadialRaySharpness.exact_cross
