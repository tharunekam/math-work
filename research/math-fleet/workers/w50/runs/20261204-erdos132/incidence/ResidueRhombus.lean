import MixedTriangleResidue
import CoarseFiberGeometry

namespace Erdos132.ResidueRhombus

open Finset
open Erdos132.MixedTriangleResidue (sq)
open Erdos132.CoarseFiberGeometry (rareLabels rare_of_light)

noncomputable section

/-- Doubled anchored Gram determinant for four vertices, in cyclic order. -/
def gram3 {K V : Type*} [CommRing K] (D : V → V → K)
    (a b c d : V) : K :=
  let A := 2*D a b
  let B := D a b+D a c-D b c
  let C := D a b+D a d-D b d
  let E := 2*D a c
  let F := D a c+D a d-D c d
  let G := 2*D a d
  A*E*G+2*B*C*F-A*F^2-E*C^2-G*B^2

theorem physical_gram3 {K V : Type*} [CommRing K]
    (P : V → K × K) (a b c d : V) :
    gram3 (sq P) a b c d = 0 := by
  unfold gram3 sq
  ring

/-- The determinant factor is valid even in degenerate characteristic. -/
theorem cycle_factor {K V : Type*} [CommRing K] (D : V → V → K)
    (a b c d : V) (t : K)
    (hab : D a b=t) (hbc : D b c=t)
    (hcd : D c d=t) (had : D a d=t) :
    gram3 D a b c d =
      2*D a c*D b d*(4*t-D a c-D b d) := by
  unfold gram3
  rw [hab,hbc,hcd,had]
  ring

/-- An equal-sided planar cycle with nonzero diagonals has the
parallelogram identity for both diagonal lengths. -/
theorem diagonal_sum {V : Type*} (P : V → ℝ × ℝ)
    (a b c d : V) (t : ℝ)
    (hab : sq P a b=t) (hbc : sq P b c=t)
    (hcd : sq P c d=t) (had : sq P a d=t)
    (hu : sq P a c ≠ 0) (hv : sq P b d ≠ 0) :
    sq P a c+sq P b d=4*t := by
  have h := (cycle_factor (sq P) a b c d t hab hbc hcd had).symm.trans
    (physical_gram3 P a b c d)
  have hn : 2*sq P a c*sq P b d ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hu) hv
  have hz := (mul_eq_zero.mp h).resolve_left hn
  linarith

/-- A fifth vertex gives another test: the two sums of opposite-vertex
squared distances differ by half the difference of the diagonals.
The original real order is used only to establish the common midpoint. -/
theorem midpoint_profile {V : Type*} (P : V → ℝ × ℝ)
    (a b c d e : V) (t : ℝ)
    (hab : sq P a b=t) (hbc : sq P b c=t)
    (hcd : sq P c d=t) (had : sq P a d=t)
    (hu : sq P a c ≠ 0) (hv : sq P b d ≠ 0) :
    2*(sq P a e+sq P c e-sq P b e-sq P d e)=sq P a c-sq P b d := by
  let x := (P a).1+(P c).1-(P b).1-(P d).1
  let y := (P a).2+(P c).2-(P b).2-(P d).2
  have hsum := diagonal_sum P a b c d t hab hbc hcd had hu hv
  have hn : x^2+y^2=0 := by
    calc
      _ = sq P a b+sq P b c+sq P c d+sq P a d-sq P a c-sq P b d := by
        dsimp [x,y]
        unfold sq
        ring
      _ = 0 := by rw [hab,hbc,hcd,had]; linarith
  have hx : x=0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg x,sq_nonneg y])
  have hy : y=0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg x,sq_nonneg y])
  have he :
      2*(sq P a e+sq P c e-sq P b e-sq P d e)-(sq P a c-sq P b d) =
      x*((P a).1+(P c).1+(P b).1+(P d).1-4*(P e).1) +
      y*((P a).2+(P c).2+(P b).2+(P d).2-4*(P e).2) := by
    dsimp [x,y]
    unfold sq
    ring
  rw [hx,hy] at he
  linarith

/-- Four light cycle edges plus a residue violation force two rare
labels. The residue map need not be injective, and the cycle need not
contain a light triangle. The fifth-vertex test is independent of
whether the diagonal-sum test survives reduction. -/
theorem two_rare_of_light_cycle {R F V L : Type*}
    [CommRing R] [CommRing F] [DecidableEq R] [DecidableEq L]
    (φ : R →+* ℝ) (inj : Function.Injective φ) (ρ : R →+* F)
    (D : V → V → R) (P : V → ℝ × ℝ)
    (metric : ∀ i j, φ (D i j)=sq P i j)
    (E : Finset (V × V)) (red : R → L) (N : ℕ)
    (a b c d e : V)
    (hab : (a,b) ∈ E) (hbc : (b,c) ∈ E)
    (hcd : (c,d) ∈ E) (had : (a,d) ∈ E)
    (hrbc : red (D b c)=red (D a b))
    (hrcd : red (D c d)=red (D a b))
    (hrad : red (D a d)=red (D a b))
    (hlight : (E.filter fun p => red (D p.1 p.2)=red (D a b)).card ≤ N)
    (hu : D a c ≠ 0) (hv : D b d ≠ 0)
    (hbad : ρ (D a c)+ρ (D b d) ≠ 4*ρ (D a b) ∨
      2*(ρ (D a e)+ρ (D c e)-ρ (D b e)-ρ (D d e)) ≠
        ρ (D a c)-ρ (D b d)) :
    2 ≤ (rareLabels E (fun p => D p.1 p.2) N).card := by
  classical
  let label : V × V → R := fun p => D p.1 p.2
  let S := rareLabels E label N
  change 2 ≤ S.card
  have h1 : D a b ∈ S := rare_of_light E label red N (a,b) hab hlight
  have h2 : D b c ∈ S := rare_of_light E label red N (b,c) hbc
    (by simpa only [label,hrbc] using hlight)
  have h3 : D c d ∈ S := rare_of_light E label red N (c,d) hcd
    (by simpa only [label,hrcd] using hlight)
  have h4 : D a d ∈ S := rare_of_light E label red N (a,d) had
    (by simpa only [label,hrad] using hlight)
  by_contra hn
  have same (z : R) (hz : z ∈ S) : z=D a b := by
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
  have eb : sq P b c=φ (D a b) := by rw [← metric b c,same _ h2]
  have ec : sq P c d=φ (D a b) := by rw [← metric c d,same _ h3]
  have ed : sq P a d=φ (D a b) := by rw [← metric a d,same _ h4]
  have ha : sq P a b=φ (D a b) := (metric a b).symm
  have hnu : sq P a c ≠ 0 := by
    intro hz
    apply hu
    apply inj
    simpa [metric] using hz
  have hnv : sq P b d ≠ 0 := by
    intro hz
    apply hv
    apply inj
    simpa [metric] using hz
  have dsum : D a c+D b d=4*D a b := by
    apply inj
    simpa [metric] using diagonal_sum P a b c d (φ (D a b)) ha eb ec ed hnu hnv
  have msum : 2*(D a e+D c e-D b e-D d e)=D a c-D b d := by
    apply inj
    simpa [metric] using midpoint_profile P a b c d e (φ (D a b)) ha eb ec ed hnu hnv
  rcases hbad with hd | hm
  · exact hd (by simpa using congrArg ρ dsum)
  · exact hm (by simpa using congrArg ρ msum)

end
end Erdos132.ResidueRhombus

#print axioms Erdos132.ResidueRhombus.physical_gram3
#print axioms Erdos132.ResidueRhombus.cycle_factor
#print axioms Erdos132.ResidueRhombus.diagonal_sum
#print axioms Erdos132.ResidueRhombus.midpoint_profile
#print axioms Erdos132.ResidueRhombus.two_rare_of_light_cycle
