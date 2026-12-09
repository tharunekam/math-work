import ThreeEllipticClusterChart
import Mathlib.RingTheory.Henselian

open Polynomial

namespace BealCM

/-- The error factor from the six branch points on the annulus joining the
two cubic charts. Here t_j=delta/(U-c_j) for the respective cluster centres. -/
def threeNodeCorrection {R : Type*} [CommRing R] (t₁ t₂ : R) (a b : Fin 3 → R) : R :=
  (∏ i, 1-t₁*a i)*(∏ i, 1-t₂*b i)

theorem three_node_correction_residue {O k : Type*} [CommRing O] [CommRing k]
    (red : O →+* k) (t₁ t₂ : O) (a b : Fin 3 → O) (h₁ : red t₁=0) (h₂ : red t₂=0) :
    red (threeNodeCorrection t₁ t₂ a b)=1 := by
  simp [threeNodeCorrection,h₁,h₂]

/-- Over a Henselian annulus of residue characteristic three the correction
unit has a square root congruent to one, by the simple root of T²-Q at one. -/
theorem three_node_hensel_square {O : Type*} [CommRing O] (I : Ideal O) [HenselianRing O I]
    (h₃ : (3:O)∈I) (t₁ t₂ : O) (a b : Fin 3 → O) (h₁ : t₁∈I) (h₂ : t₂∈I) :
    ∃ q : O, q^2=threeNodeCorrection t₁ t₂ a b ∧ q-1∈I := by
  let Q := threeNodeCorrection t₁ t₂ a b
  let f : O[X] := X^2-C Q
  let red := Ideal.Quotient.mk I
  have hq : red Q=1 := three_node_correction_residue red t₁ t₂ a b
    (Ideal.Quotient.eq_zero_iff_mem.mpr h₁) (Ideal.Quotient.eq_zero_iff_mem.mpr h₂)
  have hnear : f.eval 1∈I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change red (f.eval 1)=0
    simp [f,hq]
  have three : (3:O⧸I)=0 := by
    simpa using (Ideal.Quotient.eq_zero_iff_mem.mpr h₃ : red (3:O)=0)
  have two : (2:O⧸I)=-1 := by linear_combination three
  have hunit : IsUnit (red (f.derivative.eval 1)) := by
    simpa [f,two] using (isUnit_one.neg : IsUnit (-(1:O⧸I)))
  obtain ⟨q,hroot,hres⟩ := HenselianRing.is_henselian f (monic_X_pow_sub_C _ (by decide : 2≠0)) 1 hnear hunit
  exact ⟨q,by simpa [f,IsRoot,sub_eq_zero] using hroot,hres⟩

/-- Recover the generic sextic from the correction, with each factor
belonging to its actual cubic branch cluster. -/
theorem three_annulus_factorization {K : Type*} [Field K]
    (A B δ : K) (a b : Fin 3 → K) (hA : A≠0) (hB : B≠0) :
    (∏ i, A-δ*a i)*(∏ i, B-δ*b i) =
      (A*B)^3*threeNodeCorrection (δ/A) (δ/B) a b := by
  have hscale (X : K) (hX : X≠0) (d : Fin 3 → K) :
      (∏ i, X-δ*d i)=X^3*∏ i, 1-(δ/X)*d i := by
    calc
      _ = ∏ i, X*(1-(δ/X)*d i) := by
        apply Finset.prod_congr rfl
        intro i _
        field_simp
      _ = _ := by rw [Finset.prod_mul_distrib]; simp
  rw [hscale A hA a,hscale B hB b]
  unfold threeNodeCorrection
  ring

/-- Explicit square-root coordinates on the middle annulus. A=U-c1 and
B=U-c2. Their squares recover the two base node parameters and their product
is exactly delta, as expected for a separating node in the double cover. -/
theorem three_double_cover_node {K : Type*} [Field K]
    (A B δ κ V q : K) (a b : Fin 3 → K) (hA : A≠0) (hB : B≠0) (hV : V≠0)
    (hκ : κ^2=δ) (hq : q^2=threeNodeCorrection (δ/A) (δ/B) a b)
    (hF : V^2=(∏ i, A-δ*a i)*(∏ i, B-δ*b i)) :
    let s₁ := q*κ*A*B^2/V
    let s₂ := q*κ*B*A^2/V
    s₁^2=δ*B/A ∧ s₂^2=δ*A/B ∧ s₁*s₂=δ := by
  dsimp only
  have hv : V^2=(A*B)^3*q^2 :=
    hF.trans ((three_annulus_factorization A B δ a b hA hB).trans (by rw [hq]))
  constructor
  · field_simp [hA,hV]
    linear_combination A^3*B^4*q^2*hκ-δ*B*hv
  constructor
  · field_simp [hB,hV]
    linear_combination B^3*A^4*q^2*hκ-δ*A*hv
  · field_simp [hV]
    linear_combination A^3*B^3*q^2*hκ-δ*hv

/-- The residue of the nodal equation consists of its two coordinate axes;
their only intersection is the origin, with distinct tangent directions. -/
theorem three_node_special_fibre {O k : Type*} [CommRing O] [Field k]
    (red : O →+* k) (s₁ s₂ δ : O) (h : s₁*s₂=δ) (hδ : red δ=0) :
    red s₁=0 ∨ red s₂=0 := by
  exact mul_eq_zero.mp (by simpa [hδ] using congrArg red h)

#print axioms three_node_hensel_square
#print axioms three_annulus_factorization
#print axioms three_double_cover_node
#print axioms three_node_special_fibre
end BealCM
