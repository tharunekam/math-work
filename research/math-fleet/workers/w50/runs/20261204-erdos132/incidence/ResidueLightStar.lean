import MixedTriangleResidue
import CoarseFiberGeometry

namespace Erdos132.ResidueLightStar
open Finset
open Erdos132.MixedTriangleResidue (sq)
open Erdos132.CoarseFiberGeometry (rareLabels rare_of_light)
noncomputable section

def chordDisc {K : Type*} [CommRing K] (u v w : K) : K :=
  2*(u*v+u*w+v*w)-u^2-v^2-w^2

def starGap {K V : Type*} [CommRing K] (D : V → V → K) (a b c d : V) : K :=
  D a b*chordDisc (D b c) (D b d) (D c d) - D b c*D b d*D c d

def anchoredDet {K V : Type*} [CommRing K] (D : V → V → K) (a b c d : V) : K :=
  let A := 2*D a b
  let B := D a b+D a c-D b c
  let C := D a b+D a d-D b d
  let E := 2*D a c
  let F := D a c+D a d-D c d
  let G := 2*D a d
  A*E*G+2*B*C*F-A*F^2-E*C^2-G*B^2

theorem anchoredDet_zero {K V : Type*} [CommRing K] (P : V → K × K) (a b c d : V) :
    anchoredDet (sq P) a b c d = 0 := by
  unfold anchoredDet sq
  ring

theorem star_factor {K V : Type*} [CommRing K] (D : V → V → K)
    (a b c d : V) (hac : D a c = D a b) (had : D a d = D a b) :
    anchoredDet D a b c d = 2*starGap D a b c d := by
  unfold anchoredDet starGap chordDisc
  rw [hac,had]
  ring

theorem physical_star {V : Type*} (P : V → ℝ × ℝ) (a b c d : V)
    (hac : sq P a c = sq P a b) (had : sq P a d = sq P a b) :
    starGap (sq P) a b c d = 0 := by
  have h := anchoredDet_zero P a b c d
  rw [star_factor (sq P) a b c d hac had] at h
  linarith only [h]

/-- Cancel the factor two in the real embedding before reducing. -/
theorem specialize_star {R F V : Type*} [CommRing R] [CommRing F]
    (φ : R →+* ℝ) (inj : Function.Injective φ) (ρ : R →+* F)
    (D : V → V → R) (P : V → ℝ × ℝ)
    (metric : ∀ i j, φ (D i j) = sq P i j) (a b c d : V)
    (hac : D a c = D a b) (had : D a d = D a b) :
    starGap (fun i j => ρ (D i j)) a b c d = 0 := by
  have hc : sq P a c = sq P a b := by rw [← metric a c, ← metric a b, hac]
  have hd : sq P a d = sq P a b := by rw [← metric a d, ← metric a b, had]
  have h : starGap D a b c d = 0 := by
    apply inj
    simpa [starGap,chordDisc,metric] using physical_star P a b c d hc hd
  simpa [starGap,chordDisc] using congrArg ρ h

/-- Three light spokes and a residue violation force two rare labels,
without a light triangle or cycle. -/
theorem two_rare_of_light_star {R F V L : Type*}
    [CommRing R] [CommRing F] [DecidableEq R] [DecidableEq L]
    (φ : R →+* ℝ) (inj : Function.Injective φ) (ρ : R →+* F)
    (D : V → V → R) (P : V → ℝ × ℝ)
    (metric : ∀ i j, φ (D i j) = sq P i j)
    (E : Finset (V × V)) (red : R → L) (N : ℕ) (a b c d : V)
    (hab : (a,b) ∈ E) (hac : (a,c) ∈ E) (had : (a,d) ∈ E)
    (hrc : red (D a c) = red (D a b))
    (hrd : red (D a d) = red (D a b))
    (hlight : (E.filter fun p => red (D p.1 p.2)=red (D a b)).card ≤ N)
    (hbad : starGap (fun i j => ρ (D i j)) a b c d ≠ 0) :
    2 ≤ (rareLabels E (fun p => D p.1 p.2) N).card := by
  classical
  let label : V × V → R := fun p => D p.1 p.2
  let S := rareLabels E label N
  change 2 ≤ S.card
  have h1 : D a b ∈ S := rare_of_light E label red N (a,b) hab hlight
  have h2 : D a c ∈ S := rare_of_light E label red N (a,c) hac
    (by simpa only [label,hrc] using hlight)
  have h3 : D a d ∈ S := rare_of_light E label red N (a,d) had
    (by simpa only [label,hrd] using hlight)
  by_contra hn
  have same (z : R) (hz : z ∈ S) : z = D a b := by
    by_contra hne
    have sub : ({z,D a b} : Finset R) ⊆ S := by
      intro w hw
      simp only [mem_insert,mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hz
      · exact h1
    have hh := card_le_card sub
    simp [hne] at hh
    exact hn hh
  exact hbad (specialize_star φ inj ρ D P metric a b c d (same _ h2) (same _ h3))

/-- A zero residue radius or discriminant and three nonzero chords
automatically furnish a cubic violation, even in characteristic two. -/
theorem starGap_ne_zero_of_degenerate {F V : Type*} [Field F]
    (D : V → V → F) (a b c d : V)
    (h : D a b = 0 ∨ chordDisc (D b c) (D b d) (D c d) = 0)
    (hu : D b c ≠ 0) (hv : D b d ≠ 0) (hw : D c d ≠ 0) :
    starGap D a b c d ≠ 0 := by
  have hp : D b c*D b d*D c d ≠ 0 := mul_ne_zero (mul_ne_zero hu hv) hw
  intro hz
  rcases h with h | h
  · apply hp
    simpa [starGap,h] using hz
  · apply hp
    simpa [starGap,h] using hz

end
end Erdos132.ResidueLightStar
#print axioms Erdos132.ResidueLightStar.anchoredDet_zero
#print axioms Erdos132.ResidueLightStar.star_factor
#print axioms Erdos132.ResidueLightStar.physical_star
#print axioms Erdos132.ResidueLightStar.specialize_star
#print axioms Erdos132.ResidueLightStar.two_rare_of_light_star
#print axioms Erdos132.ResidueLightStar.starGap_ne_zero_of_degenerate
