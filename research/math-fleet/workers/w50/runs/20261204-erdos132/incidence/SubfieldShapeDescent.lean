import AffineEqualityRigidity
import AffineGramPullback
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Ring.GrindInstances

namespace Erdos132.SubfieldShapeDescent

open Erdos132.AffineEqualityRigidity (displacement squared half_of_gram)
open Erdos132.BinaryGramAxes (energy gram)
open Erdos132.CollinearRare (Plane)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

abbrev Edge := Plane × Plane

/-- Difference coordinates suffice, so the origin of an affine chart is arbitrary. -/
def Realizes (A : Finset Plane) (K : Subfield ℝ) (x y : Edge → K) (p q r s : ℝ) : Prop :=
  ∀ e ∈ A.offDiag, displacement e =
    (p*(x e:ℝ)+q*(y e:ℝ),r*(x e:ℝ)+s*(y e:ℝ))

private theorem length_in_chart {A : Finset Plane} {K : Subfield ℝ} {x y : Edge → K}
    {p q r s : ℝ} (chart : Realizes A K x y p q r s) {e : Edge} (he : e ∈ A.offDiag) :
    (x e)^2 • (p^2+r^2)+(x e*y e) • (2*(p*q+r*s))+(y e)^2 • (q^2+s^2) =
      (dist e.1 e.2)^2 := by
  rw [← squared e,chart e he]
  change (((x e)^2:K):ℝ)*(p^2+r^2)+((x e*y e:K):ℝ)*(2*(p*q+r*s))+
    (((y e)^2:K):ℝ)*(q^2+s^2)=(p*(x e:ℝ)+q*(y e:ℝ))^2+(r*(x e:ℝ)+s*(y e:ℝ))^2
  push_cast
  ring

/-- A finite affine realization with fewer than half as many rare lengths as
sites has Gram ratios in its coordinate subfield. -/
theorem descends (A : Finset Plane) (few : (rareDistances A).card<A.card/2)
    (K : Subfield ℝ) (x y : Edge → K) (p q r s : ℝ) (det : p*s-q*r≠0)
    (chart : Realizes A K x y p q r s) :
    ∃ b c : K, 2*(p*q+r*s)=(p^2+r^2)*(b:ℝ) ∧ q^2+s^2=(p^2+r^2)*(c:ℝ) := by
  classical
  have positive : p^2+r^2≠0 := by
    intro h
    have pz : p=0 := sq_eq_zero_iff.mp (by linarith only [h,sq_nonneg r,sq_nonneg p])
    have rz : r=0 := sq_eq_zero_iff.mp (by linarith only [h,sq_nonneg r,sq_nonneg p])
    exact det (by rw [pz,rz]; ring)
  obtain ⟨f,fa⟩ : ∃ f : ℝ →ₗ[K] K, f (p^2+r^2)=1 := Module.Projective.exists_dual_eq_one K positive
  let b := f (2*(p*q+r*s))
  let c := f (q^2+s^2)
  have folded {e g : Edge} (he : e ∈ A.offDiag) (hg : g ∈ A.offDiag)
      (same : dist e.1 e.2=dist g.1 g.2) :
      AffineGramPullback.form 1 (b:ℝ) (c:ℝ) (x e:ℝ) (y e:ℝ)=
      AffineGramPullback.form 1 (b:ℝ) (c:ℝ) (x g:ℝ) (y g:ℝ) := by
    have h := (length_in_chart chart he).trans
      ((congrArg (fun t : ℝ => t^2) same).trans (length_in_chart chart hg).symm)
    have image := congrArg f h
    simp only [map_add,map_smul,smul_eq_mul,fa,mul_one] at image
    change (x e)^2+(x e*y e)*b+(y e)^2*c=(x g)^2+(x g*y g)*b+(y g)^2*c at image
    have hreal := congrArg (fun z : K => (z:ℝ)) image
    push_cast at hreal
    unfold AffineGramPullback.form
    linear_combination hreal
  let U := AffineGramPullback.h p q r s (b:ℝ) (c:ℝ)
  let V := AffineGramPullback.m p q r s (b:ℝ) (c:ℝ)
  let W := AffineGramPullback.v p q r s (b:ℝ) (c:ℝ)
  have kept : ∀ e ∈ A.offDiag, ∀ g ∈ A.offDiag, dist e.1 e.2=dist g.1 g.2 →
      gram U V W (displacement e)=gram U V W (displacement g) := by
    intro e he g hg same
    rw [chart e he,chart g hg]
    change AffineGramPullback.form U V W _ _=AffineGramPullback.form U V W _ _
    rw [AffineGramPullback.transported,AffineGramPullback.transported,folded he hg same]
  have isotropic : U=W := by
    by_contra ne
    exact (not_le_of_gt few) (half_of_gram A U V W (Or.inl ne) kept)
  have orthogonal : V=0 := by
    by_contra ne
    exact (not_le_of_gt few) (half_of_gram A U V W (Or.inr ne) kept)
  obtain ⟨first,second,third⟩ := AffineGramPullback.scalar_coefficients p q r s (b:ℝ) (c:ℝ) isotropic orthogonal
  have nz : U≠0 := by
    intro zero
    change (p*s-q*r)^2=U*(p^2+r^2) at first
    rw [zero,zero_mul] at first
    exact det (sq_eq_zero_iff.mp first)
  refine ⟨b,c,?_,?_⟩
  · apply mul_left_cancel₀ nz
    linear_combination (b:ℝ)*first-second
  · apply mul_left_cancel₀ nz
    linear_combination (c:ℝ)*first-third

theorem incommensurate (A : Finset Plane) (K : Subfield ℝ) (x y : Edge → K) (p q r s : ℝ)
    (det : p*s-q*r≠0) (chart : Realizes A K x y p q r s)
    (outside : ¬ ∃ b c : K, 2*(p*q+r*s)=(p^2+r^2)*(b:ℝ) ∧ q^2+s^2=(p^2+r^2)*(c:ℝ)) :
    A.card/2 ≤ (rareDistances A).card := by
  by_contra! few
  exact outside (descends A few K x y p q r s det chart)

end Erdos132.SubfieldShapeDescent

#print axioms Erdos132.SubfieldShapeDescent.descends
#print axioms Erdos132.SubfieldShapeDescent.incommensurate
