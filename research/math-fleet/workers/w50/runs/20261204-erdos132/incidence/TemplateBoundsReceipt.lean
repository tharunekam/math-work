import FarTemplatePlacement
import RotationSignatureRarity

namespace Erdos132.TemplateBoundsReceipt
open Finset
open Erdos132.CircleIncidence (Plane)
open Erdos132.TemplateCircleBound (height)
open Erdos132.FarTemplatePlacement (span)
open OMA.S_erdos_132 (rareDistances)

/-- A five-site conclusion for any two sufficiently separated rigid bodies, uniformly
in their rotations and including point or collinear templates. -/
theorem separated_two (A B : Finset Plane) (e f : Plane ≃ᵢ Plane) {a b : Plane}
    (aA : a∈A) (bB : b∈B) (size : 5 ≤ A.card+B.card)
    (apart : max (height A) (height B)+span A+span B < dist (e a) (f b)) :
    2 ≤ (rareDistances (A.image e ∪ B.image f)).card :=
  (FarTemplatePlacement.separated A B e f aA bB apart).2.2.1 size

theorem separated_many (A B : Finset Plane) (e f : Plane ≃ᵢ Plane) {a b : Plane} (k : ℕ)
    (aA : a∈A) (bB : b∈B) (size : 4*k ≤ A.card+B.card)
    (apart : max (height A) (height B)+span A+span B < dist (e a) (f b)) :
    k ≤ (rareDistances (A.image e ∪ B.image f)).card := by
  have bound := (FarTemplatePlacement.separated A B e f aA bB apart).2.2.2
  omega
end Erdos132.TemplateBoundsReceipt
#print axioms Erdos132.TemplateBoundsReceipt.separated_two
#print axioms Erdos132.TemplateBoundsReceipt.separated_many
#print axioms Erdos132.RotationSignatureRarity.product_bound
