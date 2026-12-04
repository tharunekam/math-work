module
public import AnchorGram
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public section

namespace Erdos132.Seven
open Erdos132.PlanarGram
open scoped BigOperators
variable {K : Type*} [CommRing K] {ι : Type*}

/-- Polynomial equation for the norm of an extension code. -/
@[expose] def normConstraint (L : ι → ι → K) (a b c i : ι) : K :=
  residual (L a b) (L a c) (L b c) (ipCode (L a b) (L a i) (L b i))
    (ipCode (L a c) (L a i) (L c i)) (L a i)

/-- Polynomial equation for the distance between two extension codes. -/
@[expose] def pairConstraint (L : ι → ι → K) (a b c i j : ι) : K :=
  residual (L a b) (L a c) (L b c)
    (ipCode (L a b) (L a i) (L b i) - ipCode (L a b) (L a j) (L b j))
    (ipCode (L a c) (L a i) (L c i) - ipCode (L a c) (L a j) (L c j)) (L i j)

private theorem mapResidual (φ : K →+* ℝ) (a b c p q l : K) :
    φ (residual a b c p q l) = residual (φ a) (φ b) (φ c) (φ p) (φ q) (φ l) := by
  have four : φ (4 : K) = 4 := map_natCast φ 4
  simp only [residual,map_add,map_sub,map_mul,map_pow,four]

private theorem mapIP (φ : K →+* ℝ) (a d e : K) :
    φ (ipCode a d e) = ipCode (φ a) (φ d) (φ e) := by simp [ipCode]

theorem norm_vanish (φ : K →+* ℝ) (L : ι → ι → K) (pts : ι → Plane) (k : ℝ) (hk : k ≠ 0)
    (h : ∀ i j, sqDist (pts i) (pts j) = k * φ (L i j)) (a b c i : ι) :
    φ (normConstraint L a b c i) = 0 := by
  have e := extension_residual (pts a) (pts b) (pts c) (pts i)
  simp only [h,ipCode,← mul_add,← mul_sub,scale_residual] at e
  simpa only [normConstraint,mapResidual,mapIP,ipCode,map_sub,map_add] using
    (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hk)

theorem pair_vanish (φ : K →+* ℝ) (L : ι → ι → K) (pts : ι → Plane) (k : ℝ) (hk : k ≠ 0)
    (h : ∀ i j, sqDist (pts i) (pts j) = k * φ (L i j)) (a b c i j : ι) :
    φ (pairConstraint L a b c i j) = 0 := by
  have e := pair_residual (pts a) (pts b) (pts c) (pts i) (pts j)
  simp only [h,ipCode,← mul_add,← mul_sub,scale_residual] at e
  simpa only [pairConstraint,mapResidual,mapIP,map_sub,map_add,ipCode] using
    (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hk)

/-- Bézout exclusion for a finite labeled configuration. The index s selects
norm and pair equations witnessing the branch, and φ evaluates coefficients
and the rare parameter in the reals. -/
theorem bezout_excludes_nonzero {η : Type*} (s : Finset η) (L : ι → ι → K) (a b c : ι)
    (f w : η → K) (shape : ∀ t ∈ s,
      (∃ i, f t = normConstraint L a b c i) ∨ (∃ i j, f t = pairConstraint L a b c i j))
    (g : K) (cert : ∑ t ∈ s, w t * f t = g)
    (φ : K →+* ℝ) (hg : φ g ≠ 0) (pts : ι → Plane) (k : ℝ) (hk : k ≠ 0)
    (realizes : ∀ i j, sqDist (pts i) (pts j) = k * φ (L i j)) : False := by
  have zero (t) (ht : t ∈ s) : φ (f t) = 0 := by
    rcases shape t ht with ⟨i,eq⟩ | ⟨i,j,eq⟩
    · rw [eq]; exact norm_vanish φ L pts k hk realizes a b c i
    · rw [eq]; exact pair_vanish φ L pts k hk realizes a b c i j
  have h := congrArg φ cert
  rw [map_sum] at h
  have z : (∑ t ∈ s, φ (w t * f t)) = 0 := Finset.sum_eq_zero
    (fun t ht => by rw [map_mul,zero t ht,mul_zero])
  exact hg (h.symm.trans z)

theorem bezout_excludes {η : Type*} (s : Finset η) (L : ι → ι → K) (a b c : ι)
    (f w : η → K) (shape : ∀ t ∈ s,
      (∃ i, f t = normConstraint L a b c i) ∨ (∃ i j, f t = pairConstraint L a b c i j))
    (cert : ∑ t ∈ s, w t * f t = 1)
    (φ : K →+* ℝ) (pts : ι → Plane) (k : ℝ) (hk : k ≠ 0)
    (realizes : ∀ i j, sqDist (pts i) (pts j) = k * φ (L i j)) : False :=
  bezout_excludes_nonzero s L a b c f w shape 1 cert φ (by simp) pts k hk realizes

/-- Direct specialization to the seven-site polynomial ring. The coefficient
homomorphism specifies the chosen real embedding of the frequent ratio.
The argument y is the real value of the rare squared length. -/
theorem seven_polynomial_exclusion {η : Type*} (s : Finset η)
    (L : Fin 7 → Fin 7 → Polynomial K) (a b c : Fin 7) (f w : η → Polynomial K)
    (shape : ∀ t ∈ s, (∃ i, f t = normConstraint L a b c i) ∨
      (∃ i j, f t = pairConstraint L a b c i j))
    (cert : ∑ t ∈ s, w t * f t = 1)
    (emb : K →+* ℝ) (y : ℝ) (pts : Fin 7 → Plane) (k : ℝ) (hk : k ≠ 0)
    (realizes : ∀ i j, sqDist (pts i) (pts j) = k * Polynomial.eval₂ emb y (L i j)) :
    False :=
  bezout_excludes s L a b c f w shape cert (Polynomial.eval₂RingHom emb y) pts k hk realizes

/-- A saturated certificate can have any right-hand side g whose evaluation
at the admissible parameter is nonzero. -/
theorem seven_polynomial_exclusion_nonzero {η : Type*} (s : Finset η)
    (L : Fin 7 → Fin 7 → Polynomial K) (a b c : Fin 7) (f w : η → Polynomial K)
    (shape : ∀ t ∈ s, (∃ i, f t = normConstraint L a b c i) ∨
      (∃ i j, f t = pairConstraint L a b c i j))
    (g : Polynomial K) (cert : ∑ t ∈ s, w t * f t = g)
    (emb : K →+* ℝ) (y : ℝ) (hg : Polynomial.eval₂ emb y g ≠ 0) (pts : Fin 7 → Plane) (k : ℝ) (hk : k ≠ 0)
    (realizes : ∀ i j, sqDist (pts i) (pts j) = k * Polynomial.eval₂ emb y (L i j)) :
    False :=
  bezout_excludes_nonzero s L a b c f w shape g cert (Polynomial.eval₂RingHom emb y) hg pts k hk realizes

theorem admissible_product_ne (x y : ℝ) (hy : y ≠ 0) (h1 : y ≠ 1) (hx : y ≠ x)
    (a b c : ℕ) : y^a*(y-1)^b*(y-x)^c ≠ 0 :=
  mul_ne_zero (mul_ne_zero (pow_ne_zero _ hy) (pow_ne_zero _ (sub_ne_zero.mpr h1)))
    (pow_ne_zero _ (sub_ne_zero.mpr hx))

end Erdos132.Seven
#print axioms Erdos132.Seven.bezout_excludes

#print axioms Erdos132.Seven.seven_polynomial_exclusion
#print axioms Erdos132.Seven.seven_polynomial_exclusion_nonzero
#print axioms Erdos132.Seven.admissible_product_ne
