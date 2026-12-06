import BinaryGramAxes
import RealReflectionRarity

namespace Erdos132.AffineEqualityRigidity

open Finset Erdos132.CollinearRare
open Erdos132.BinaryGramAxes (energy gram frame)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

def coordinates (x : Plane) : ℝ × ℝ := (x 0,x 1)
noncomputable def displacement (e : Plane × Plane) : ℝ × ℝ := coordinates e.1-coordinates e.2

private theorem coordinates_injective : Function.Injective coordinates := by
  intro x y same
  ext i
  fin_cases i
  · exact congrArg Prod.fst same
  · exact congrArg Prod.snd same

theorem squared (e : Plane × Plane) : energy (displacement e)=(dist e.1 e.2)^2 :=
  (Erdos132.PlanarGram.sqDist_coords e.1 e.2).symm

/-- A nonscalar quadratic form that is constant on every realized distance
class forces at least half as many canonical rare lengths as points. -/
theorem half_of_gram (A : Finset Plane) (a b c : ℝ) (nonscalar : a≠c ∨ b≠0)
    (preserved : ∀ e ∈ A.offDiag, ∀ h ∈ A.offDiag, dist e.1 e.2=dist h.1 h.2 →
      gram a b c (displacement e)=gram a b c (displacement h)) :
    A.card/2 ≤ (rareDistances A).card := by
  obtain ⟨p,q,nz,axes⟩ := BinaryGramAxes.diagonalize a b c nonscalar
  let coord (x : Plane) := frame p q (coordinates x)
  apply RealReflectionRarity.half_card A coord
  · intro x _ y _ same
    exact coordinates_injective (BinaryGramAxes.injective nz same)
  · intro e he h hh same
    have norm : energy (displacement e)=energy (displacement h) := by rw [squared,squared,same]
    have components := axes (displacement e) (displacement h) norm (preserved e he h hh same)
    unfold displacement at components
    rw [BinaryGramAxes.subtract,BinaryGramAxes.subtract] at components
    exact components

noncomputable def affine (a b c d tx ty : ℝ) (x : Plane) : Plane :=
  !₂[a*x 0+b*x 1+tx,c*x 0+d*x 1+ty]

/-- The finite labeled equal-distance relations are respected. The numerical
lengths themselves may change. -/
def Preserves (A : Finset Plane) (T : Plane → Plane) : Prop :=
  ∀ e ∈ A.offDiag, ∀ h ∈ A.offDiag, dist e.1 e.2=dist h.1 h.2 →
    dist (T e.1) (T e.2)=dist (T h.1) (T h.2)

theorem measured (a b c d tx ty : ℝ) (x y : Plane) :
    (dist (affine a b c d tx ty x) (affine a b c d tx ty y))^2 =
      gram (a^2+c^2) (2*(a*b+c*d)) (b^2+d^2) (displacement (x,y)) := by
  change Erdos132.PlanarGram.sqDist (affine a b c d tx ty x) (affine a b c d tx ty y) = _
  rw [Erdos132.PlanarGram.sqDist_coords]
  change ((a*x 0+b*x 1+tx)-(a*y 0+b*y 1+tx))^2+
    ((c*x 0+d*x 1+ty)-(c*y 0+d*y 1+ty))^2 =
    (a^2+c^2)*(x 0-y 0)^2+(2*(a*b+c*d))*(x 0-y 0)*(x 1-y 1)+(b^2+d^2)*(x 1-y 1)^2
  ring

theorem half_of_affine (A : Finset Plane) (a b c d tx ty : ℝ)
    (deforms : a^2+c^2≠b^2+d^2 ∨ a*b+c*d≠0)
    (preserved : Preserves A (affine a b c d tx ty)) :
    A.card/2 ≤ (rareDistances A).card := by
  apply half_of_gram A (a^2+c^2) (2*(a*b+c*d)) (b^2+d^2)
  · exact deforms.imp id (fun ne => mul_ne_zero (by norm_num) ne)
  · intro e he h hh equal
    exact (measured a b c d tx ty e.1 e.2).symm.trans
      ((congrArg (fun r : ℝ => r^2) (preserved e he h hh equal)).trans
        (measured a b c d tx ty h.1 h.2))

/-- Below the half-cardinality threshold every preserving affine transformation
has orthogonal columns of equal norm, including the constant map. -/
theorem conformal_columns (A : Finset Plane) (few : (rareDistances A).card<A.card/2)
    (a b c d tx ty : ℝ) (preserved : Preserves A (affine a b c d tx ty)) :
    a^2+c^2=b^2+d^2 ∧ a*b+c*d=0 := by
  constructor
  · by_contra ne
    exact (not_le_of_gt few) (half_of_affine A a b c d tx ty (Or.inl ne) preserved)
  · by_contra ne
    exact (not_le_of_gt few) (half_of_affine A a b c d tx ty (Or.inr ne) preserved)

/-- Every nonsingular affine transformation preserving the equal-distance
relations of a below-threshold configuration is a similarity on the entire plane. -/
theorem similarity_of_few (A : Finset Plane) (few : (rareDistances A).card<A.card/2)
    (a b c d tx ty : ℝ) (nonsingular : a*d-b*c≠0)
    (preserved : Preserves A (affine a b c d tx ty)) :
    ∃ s : ℝ, 0<s ∧ ∀ x y : Plane,
      dist (affine a b c d tx ty x) (affine a b c d tx ty y)=s*dist x y := by
  obtain ⟨same,orthogonal⟩ := conformal_columns A few a b c d tx ty preserved
  have positive : 0<a^2+c^2 := by
    by_contra! small
    have a2 : a^2=0 := by linarith only [small,sq_nonneg a,sq_nonneg c]
    have c2 : c^2=0 := by linarith only [small,sq_nonneg a,sq_nonneg c]
    exact nonsingular (by rw [sq_eq_zero_iff.mp a2,sq_eq_zero_iff.mp c2]; ring)
  refine ⟨Real.sqrt (a^2+c^2),Real.sqrt_pos.mpr positive,?_⟩
  intro x y
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)).mp
  rw [measured,mul_pow,Real.sq_sqrt positive.le,← squared (x,y)]
  unfold gram energy
  rw [orthogonal,← same]
  ring

end Erdos132.AffineEqualityRigidity

#print axioms Erdos132.AffineEqualityRigidity.half_of_gram
#print axioms Erdos132.AffineEqualityRigidity.half_of_affine
#print axioms Erdos132.AffineEqualityRigidity.conformal_columns
#print axioms Erdos132.AffineEqualityRigidity.similarity_of_few
