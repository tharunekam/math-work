import ResidualSpecialization
import ResidualCarrierRealization

namespace Erdos132.ResidualSpecialization

open Polynomial
open Erdos132.ResidualCarrierIdentities (Vec atRoot)

def asPolynomial : Vec → Polynomial ℤ
  | [] => 0
  | a::s => C a + X*asPolynomial s

theorem cast_values {K : Type*} [CommRing K] (u : K) (x : Vec) :
    (asPolynomial x).eval₂ (Int.castRingHom K) u = atRoot u x := by
  induction x with
  | nil => simp [asPolynomial,atRoot]
  | cons a s ih => simp [asPolynomial,atRoot,ih]

theorem lift_equal {S : Type*} [CommRing S] (f : Polynomial ℤ) (mono : f.Monic)
    (irr : Irreducible (f.map (algebraMap ℤ ℚ)))
    (E : Polynomial ℚ →+* ℝ) (F : Polynomial ℤ →+* S)
    (hE : E (f.map (algebraMap ℤ ℚ))=0) (hF : F f=0)
    (a b : Polynomial ℤ) (real : E (a.map (algebraMap ℤ ℚ))=E (b.map (algebraMap ℤ ℚ))) :
    F a=F b := by
  apply sub_eq_zero.mp
  rw [←map_sub]
  apply reduce_zero f mono irr E F hE hF
  simpa only [Polynomial.map_sub,map_sub,sub_eq_zero] using real

/-- On all measured integer polynomials, the residue value factors through the real
value. The extension away from measured values is immaterial to the counting bound. -/
theorem spectrum_map {S : Type*} [CommRing S] (f : Polynomial ℤ) (mono : f.Monic)
    (irr : Irreducible (f.map (algebraMap ℤ ℚ)))
    (E : Polynomial ℚ →+* ℝ) (F : Polynomial ℤ →+* S)
    (hE : E (f.map (algebraMap ℤ ℚ))=0) (hF : F f=0) :
    ∃ φ : ℝ → S, ∀ a : Polynomial ℤ, φ (E (a.map (algebraMap ℤ ℚ)))=F a := by
  classical
  refine ⟨fun r => if h : ∃ a : Polynomial ℤ, E (a.map (algebraMap ℤ ℚ))=r
    then F h.choose else 0,?_⟩
  intro a
  have witness : ∃ b : Polynomial ℤ, E (b.map (algebraMap ℤ ℚ))=E (a.map (algebraMap ℤ ℚ)) :=
    ⟨a,rfl⟩
  rw [dif_pos witness]
  exact lift_equal f mono irr E F hE hF _ _ witness.choose_spec

/-- Eight distinct residues in a single list of old squared lengths and candidate
spokes force at least eight real investigated lengths, even with a common scale. -/
theorem bound_image {S : Type*} [CommRing S] [DecidableEq S] (f : Polynomial ℤ) (mono : f.Monic)
    (irr : Irreducible (f.map (algebraMap ℤ ℚ)))
    (E : Polynomial ℚ →+* ℝ) (F : Polynomial ℤ →+* S)
    (hE : E (f.map (algebraMap ℤ ℚ))=0) (hF : F f=0)
    (xs : List (Polynomial ℤ)) (L : Finset ℝ) (scale : ℝ)
    (represented : ∀ a∈xs, ∃ d∈L, E (a.map (algebraMap ℤ ℚ))=scale*d) :
    (xs.map F).toFinset.card≤L.card := by
  classical
  obtain ⟨φ,hφ⟩ := spectrum_map f mono irr E F hE hF
  calc
    _ ≤ (L.image (fun r=>φ (scale*r))).card := by
      apply Finset.card_le_card
      intro y hy
      obtain ⟨a,ha,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
      obtain ⟨d,hd,ev⟩ := represented a ha
      exact Finset.mem_image.mpr ⟨d,hd,by rw [←ev,hφ,eq]⟩
    _ ≤ _ := Finset.card_image_le

#print axioms lift_equal
#print axioms spectrum_map
#print axioms bound_image

end Erdos132.ResidualSpecialization
