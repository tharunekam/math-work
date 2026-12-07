import BisectorRarity
import CoarsenLengths

namespace Erdos132.BisectorModel

open DiameterArc OddPlaneTransport RotationDivisibility BisectorGeometry BisectorRarity
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

theorem model_two (A : Finset ℂ) (zero : (0:ℂ) ∈ A) (one : (1:ℂ) ∈ A)
    (diam : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ 1) (five : 5 ≤ A.card)
    (bis : ∀ x ∈ interior A, dist x 0 = dist x 1) :
    2 ≤ (rareDistances (model A)).card := by
  classical
  by_contra! few
  have oneRare := diameter_mem A zero one diam
  have count := size zero one
  obtain ⟨x,hx,y,hy,neq,short⟩ := close_pair (interior A) (by omega)
    (fun z hz => real_half (bis z hz)) (fun a ha b hb => diam _ (inside.mp ha).1 _ (inside.mp hb).1)
  have shortRare := transport (inside.mp hx).1 (inside.mp hy).1 neq
    (short_count A zero one bis (dist_pos.mpr neq) short)
  have eq := Finset.card_le_one.mp (by omega : (rareDistances (model A)).card≤1)
    (dist x y) shortRare 1 oneRare
  linarith


theorem transfer (A : Finset ℂ) (F : ℂ → ℂ) (inj : Set.InjOn F A)
    (copies : ∀ x ∈ A, ∀ y ∈ A, ∀ a ∈ A, ∀ b ∈ A, dist x y = dist a b →
      dist (F x) (F y) = dist (F a) (F b))
    (zero : (0:ℂ) ∈ A.image F) (one : (1:ℂ) ∈ A.image F)
    (diam : ∀ x ∈ A.image F, ∀ y ∈ A.image F, dist x y ≤ 1) (five : 5 ≤ A.card)
    (bis : ∀ x ∈ interior (A.image F), dist x 0 = dist x 1) :
    2 ≤ (rareDistances (model A)).card := by
  classical
  let g (p : Plane) := e (F (e.symm p))
  have target : (model A).image g = model (A.image F) := by
    ext v
    simp [model,g,Finset.image_image,Function.comp_def]
  have gi : Set.InjOn g (model A) := by
    intro x hx y hy eq
    exact e.symm.injective (inj (inverse_member hx) (inverse_member hy) (e.injective eq))
  have gc (x : Plane) (hx : x ∈ model A) (y : Plane) (hy : y ∈ model A)
      (a : Plane) (ha : a ∈ model A) (b : Plane) (hb : b ∈ model A)
      (eq : dist x y = dist a b) : dist (g x) (g y) = dist (g a) (g b) := by
    simp only [g,e.dist_map]
    apply copies _ (inverse_member hx) _ (inverse_member hy) _ (inverse_member ha) _ (inverse_member hb)
    simpa only [e.symm.dist_map] using eq
  by_contra! few
  have reduced := CoarsenLengths.few g gi gc (by omega)
  rw [target] at reduced
  have enough : 5 ≤ (A.image F).card := by rwa [Finset.card_image_of_injOn inj]
  have high := model_two (A.image F) zero one diam enough bis
  omega

#print axioms model_two
#print axioms transfer

end Erdos132.BisectorModel
