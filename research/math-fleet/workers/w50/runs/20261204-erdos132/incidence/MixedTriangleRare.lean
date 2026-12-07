import MixedTriangleResidue
import CoarseFiberGeometry

namespace Erdos132.MixedTriangleRare

open Finset
open Erdos132.MixedTriangleResidue
open Erdos132.CoarseFiberGeometry (rareLabels rare_of_light)

noncomputable section

/-- A light triangle cannot consist solely of the unique rare distance if
a second triangle's reduced Heron discriminant has the wrong square class.
The coarse map and residue map are independent; the residue map acts only
on the exact label ring, not on the coordinates. -/
theorem two_rare_of_mixed_triangle {R K F V L : Type*}
    [CommRing R] [CommRing K] [Field F] [DecidableEq R] [DecidableEq L]
    (φ : R →+* K) (inj : Function.Injective φ) (ρ : R →+* F)
    (D : V → V → R) (P : V → K × K)
    (metric : ∀ i j, φ (D i j) = sq P i j)
    (E : Finset (V × V)) (red : R → L) (N : ℕ)
    (a b c d e f : V)
    (hab : (a,b) ∈ E) (hac : (a,c) ∈ E) (hbc : (b,c) ∈ E)
    (hra : red (D a c) = red (D a b))
    (hrb : red (D b c) = red (D a b))
    (hlight : (E.filter fun x => red (D x.1 x.2) = red (D a b)).card ≤ N)
    (hthree : (3 : F) ≠ 0) (ht : ρ (D a b) ≠ 0)
    (hbad : ∀ z : F, delta (fun i j => ρ (D i j)) d e f ≠ 3*z^2) :
    2 ≤ (rareLabels E (fun x => D x.1 x.2) N).card := by
  classical
  let label : V × V → R := fun x => D x.1 x.2
  let S := rareLabels E label N
  change 2 ≤ S.card
  have h1 : D a b ∈ S := rare_of_light E label red N (a,b) hab hlight
  have h2 : D a c ∈ S := rare_of_light E label red N (a,c) hac
    (by simpa only [label,hra] using hlight)
  have h3 : D b c ∈ S := rare_of_light E label red N (b,c) hbc
    (by simpa only [label,hrb] using hlight)
  by_contra hn
  have same (x : R) (hx : x ∈ S) : x = D a b := by
    by_contra hne
    have sub : ({x,D a b} : Finset R) ⊆ S := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hx
      · exact h1
    have hh := card_le_card sub
    simp [hne] at hh
    exact hn hh
  have eqac : D a c = D a b := same _ h2
  have eqbc : D b c = D a b := same _ h3
  let T : V → V → F := fun i j => ρ (D i j)
  have hdelta : delta T a b c = 3*(ρ (D a b))^2 := by
    unfold delta T
    rw [eqac,eqbc]
    ring
  have hnonzero : delta T a b c ≠ 0 := by
    rw [hdelta]
    exact mul_ne_zero hthree (pow_ne_zero 2 ht)
  have hmix : mixed T a b c d e f ^ 2 = delta T a b c * delta T d e f :=
    specialize_square φ inj ρ D P metric a b c d e f
  obtain ⟨z,hz⟩ := square_class_transfer T a b c d e f hnonzero hmix
  apply hbad (ρ (D a b)*z)
  change delta T d e f = 3*(ρ (D a b)*z)^2
  rw [hz,hdelta]
  ring

/-- In particular a nonzero isosceles-right residue triangle is a
witness against a unique rare distance when three is nonsquare. -/
theorem two_rare_of_light_and_right {R K F V L : Type*}
    [CommRing R] [CommRing K] [Field F] [DecidableEq R] [DecidableEq L]
    (φ : R →+* K) (inj : Function.Injective φ) (ρ : R →+* F)
    (D : V → V → R) (P : V → K × K)
    (metric : ∀ i j, φ (D i j) = sq P i j)
    (E : Finset (V × V)) (red : R → L) (N : ℕ)
    (a b c d e f : V)
    (hab : (a,b) ∈ E) (hac : (a,c) ∈ E) (hbc : (b,c) ∈ E)
    (hra : red (D a c) = red (D a b))
    (hrb : red (D b c) = red (D a b))
    (hlight : (E.filter fun x => red (D x.1 x.2) = red (D a b)).card ≤ N)
    (h2 : (2 : F) ≠ 0) (ht : ρ (D a b) ≠ 0)
    (hns : ∀ z : F, z^2 ≠ 3) (s : F) (hs : s ≠ 0)
    (hde : ρ (D d e) = s) (hdf : ρ (D d f) = s)
    (hef : ρ (D e f) = 2*s) :
    2 ≤ (rareLabels E (fun x => D x.1 x.2) N).card := by
  have hthree : (3 : F) ≠ 0 := by
    intro h
    exact hns 0 (by simp [h])
  apply two_rare_of_mixed_triangle φ inj ρ D P metric E red N a b c d e f
    hab hac hbc hra hrb hlight hthree ht
  intro z hz
  have hh : 4*s^2 = 3*z^2 := by
    calc
      _ = delta (fun i j => ρ (D i j)) d e f := by
        unfold delta
        rw [hde,hdf,hef]
        ring
      _ = _ := hz
  have hzn : z ≠ 0 := by
    intro hz0
    rw [hz0] at hh
    have hfour : (4 : F) ≠ 0 := by
      rw [show (4 : F) = 2*2 by ring]
      exact mul_ne_zero h2 h2
    have hne := mul_ne_zero hfour (pow_ne_zero 2 hs)
    exact hne (by simpa using hh)
  apply hns (2*s/z)
  rw [div_pow]
  apply (div_eq_iff (pow_ne_zero 2 hzn)).mpr
  calc
    (2*s)^2 = 4*s^2 := by ring
    _ = 3*z^2 := hh

end
end Erdos132.MixedTriangleRare

#print axioms Erdos132.MixedTriangleRare.two_rare_of_mixed_triangle
#print axioms Erdos132.MixedTriangleRare.two_rare_of_light_and_right
