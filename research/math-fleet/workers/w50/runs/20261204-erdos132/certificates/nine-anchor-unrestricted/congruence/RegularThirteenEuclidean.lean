import RegularThirteenPhysical
import PlanarGram

namespace Erdos132.RegularThirteenPhysical

open Erdos132.PlanarGram (Plane)
open Erdos132.RegularThirteenWords (Row digit orbit151 orbit213 orbit214)

noncomputable def toPlane : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr

noncomputable def coordinates (p : Fin 13 ↪ Plane) : Fin 13 ↪ ℂ :=
  p.trans toPlane.symm.toLinearEquiv.toEquiv.toEmbedding

def actualWord (r : Row) (p : Fin 13 → Plane) (d : ℕ → ℝ) : Prop :=
  ∀ i j : Fin 13,i<j → dist (p i) (p j)=d (digit r.word i.val j.val)

theorem charts (r : Row) (p : Fin 13 ↪ Plane) (d : ℕ → ℝ) (actual : actualWord r p d) :
    wordRealized r (coordinates p) d := by
  intro i j ne
  change ‖toPlane.symm (p i)-toPlane.symm (p j)‖=_
  rw [←dist_eq_norm,toPlane.symm.dist_map]
  rcases lt_or_gt_of_ne ne with ij | ji
  · exact actual i j ij
  · rw [dist_comm]
    have tag : digit r.word j.val i.val=digit r.word i.val j.val := by
      simp only [digit,Nat.min_comm j.val i.val,Nat.max_comm j.val i.val]
    exact (actual j i ji).trans (congrArg d tag)

theorem plane151 (p : Fin 13 ↪ Plane) (d : ℕ → ℝ) (actual : actualWord orbit151 p d) :
    let q := coordinates p
    let c := q (siteIndex orbit151 12)
    ∃ z : ℂ,z^12=1 ∧ ∀ j<12,q (siteIndex orbit151 j)-c=
      (q (siteIndex orbit151 0)-c)*z^j :=
  rigid151 (coordinates p) d (charts orbit151 p d actual)

theorem plane213 (p : Fin 13 ↪ Plane) (d : ℕ → ℝ) (actual : actualWord orbit213 p d) :
    let q := coordinates p
    let c := q (siteIndex orbit213 12)
    ∃ z : ℂ,z^13=1 ∧ z≠1 ∧ ∀ j<12,q (siteIndex orbit213 j)-c=
      (q (siteIndex orbit213 0)-c)*z^j :=
  rigid213 (coordinates p) d (charts orbit213 p d actual)

theorem plane214 (p : Fin 13 ↪ Plane) (d : ℕ → ℝ) (actual : actualWord orbit214 p d) :
    ∃ c a z : ℂ,a≠0 ∧ z^13=1 ∧ ∀ j<13,
      coordinates p (siteIndex orbit214 j)=c+a*z^j :=
  rigid214 (coordinates p) d (charts orbit214 p d actual)

end Erdos132.RegularThirteenPhysical
#print axioms Erdos132.RegularThirteenPhysical.plane151
#print axioms Erdos132.RegularThirteenPhysical.plane213
#print axioms Erdos132.RegularThirteenPhysical.plane214
