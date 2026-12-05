import PhysicalRotationSpectrum
import GenericTemplateRarity

namespace Erdos132.RotationSignatureRarity

open Finset
open Erdos132.GenericRotationSpectrum (signature signatures exceptional physical_exact_card)
open Erdos132.TemplatePlacement (place)
open Erdos132.RegularRingCoordinates (chart)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical ComplexConjugate

/-- Every distinct pair invariant gives a distinct rare distance after the
same generic relative rotation, with or without the common center. -/
theorem invariant_bound (A B : Finset ℂ) (nonA : A.Nonempty) (nonB : B.Nonempty)
    (ha : ∀ a ∈ A, a ≠ 0) (hb : ∀ b ∈ B, b ≠ 0) :
    ∃ E : Finset ℂ, ∀ u : ℂ, ‖u‖=1 → u∉E → ∀ c : ℂ,
      let S := place c 1 A ∪ place c u B
      (signatures A B).card ≤ (rareDistances S).card ∧
      (signatures A B).card ≤ (rareDistances (S ∪ {chart c})).card := by
  obtain ⟨E,_,generic⟩ := GenericTemplateRarity.generic A B nonA nonB ha hb
  refine ⟨E ∪ exceptional (signatures A B),?_⟩
  intro u unit outside c
  have good := fun (h : u∈E) => outside (mem_union_left _ h)
  have more := fun (h : u∈exceptional (signatures A B)) => outside (mem_union_right _ h)
  obtain ⟨plain,center,_,_⟩ := generic u unit good c
  have size := physical_exact_card A B unit more c
  change _ = (signatures A B).card at size
  exact ⟨size ▸ card_le_card plain,size ▸ card_le_card center⟩

private theorem norm_of_square {a b : ℂ} (eq : ‖a‖^2=‖b‖^2) : ‖a‖=‖b‖ := by
  have roots := congrArg Real.sqrt eq
  simpa only [Real.sqrt_sq (norm_nonneg _)] using roots

private theorem products (a b : ℂ) : ‖b*conj a‖^2=‖a‖^2*‖b‖^2 := by
  rw [norm_mul,Complex.norm_conj,mul_pow,mul_comm]

/-- If separately all radial levels are distinct and the two sets of levels
are disjoint, each ordered cross pair has its own invariant. -/
theorem radial_injective {A B : Finset ℂ}
    (first : Set.InjOn (fun x : ℂ => ‖x‖) (A : Set ℂ))
    (second : Set.InjOn (fun x : ℂ => ‖x‖) (B : Set ℂ))
    (apart : ∀ a ∈ A, ∀ b ∈ B, ‖a‖ ≠ ‖b‖) :
    Set.InjOn signature ((A ×ˢ B : Finset (ℂ × ℂ)) : Set (ℂ × ℂ)) := by
  rintro ⟨a,b⟩ ab ⟨x,y⟩ xy same
  obtain ⟨ha,hb⟩ := mem_product.mp ab
  obtain ⟨hx,hy⟩ := mem_product.mp xy
  have sum := congrArg Prod.fst same
  change ‖a‖^2+‖b‖^2=‖x‖^2+‖y‖^2 at sum
  have coeff := congrArg Prod.snd same
  change b*conj a=y*conj x at coeff
  have product := congrArg (fun z : ℂ => ‖z‖^2) coeff
  change ‖b*conj a‖^2=‖y*conj x‖^2 at product
  rw [products,products] at product
  have zero : (‖a‖^2-‖x‖^2)*(‖a‖^2-‖y‖^2)=0 := by
    linear_combination ‖a‖^2*sum-product
  have notSwapped : ‖a‖^2-‖y‖^2 ≠ 0 :=
    fun h => apart a ha y hy (norm_of_square (sub_eq_zero.mp h))
  have eqA := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right notSwapped)
  have eqB : ‖b‖^2=‖y‖^2 := by linarith only [sum,eqA]
  exact Prod.ext (first ha hx (norm_of_square eqA)) (second hb hy (norm_of_square eqB))

/-- Under radial injectivity, all |A|*|B| cross pairs give different rare
distances outside a finite set of angles. -/
theorem product_bound (A B : Finset ℂ) (nonA : A.Nonempty) (nonB : B.Nonempty)
    (ha : ∀ a ∈ A, a ≠ 0) (hb : ∀ b ∈ B, b ≠ 0)
    (first : Set.InjOn (fun x : ℂ => ‖x‖) (A : Set ℂ))
    (second : Set.InjOn (fun x : ℂ => ‖x‖) (B : Set ℂ))
    (apart : ∀ a ∈ A, ∀ b ∈ B, ‖a‖ ≠ ‖b‖) :
    ∃ E : Finset ℂ, ∀ u : ℂ, ‖u‖=1 → u∉E → ∀ c : ℂ,
      let S := place c 1 A ∪ place c u B
      A.card*B.card ≤ (rareDistances S).card ∧
      A.card*B.card ≤ (rareDistances (S ∪ {chart c})).card := by
  have count : (signatures A B).card=A.card*B.card := by
    change ((A ×ˢ B).image signature).card=_
    rw [card_image_of_injOn (radial_injective first second apart),card_product]
  simpa only [count] using invariant_bound A B nonA nonB ha hb

end Erdos132.RotationSignatureRarity
#print axioms Erdos132.RotationSignatureRarity.invariant_bound
#print axioms Erdos132.RotationSignatureRarity.radial_injective
#print axioms Erdos132.RotationSignatureRarity.product_bound
