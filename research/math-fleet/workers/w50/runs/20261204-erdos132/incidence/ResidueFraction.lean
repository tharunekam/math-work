import ResiduePlane
import Mathlib.RingTheory.Localization.Integer

namespace Erdos132.ResiduePlane

open Erdos132.PlanarGram
open OMA.S_erdos_132 (rareDistances)

variable {R F : Type*} [CommRing R] [IsDomain R] [Field F] [CharP F 2] [LinearOrder F]

/-- Equality of ordinary lengths suffices. Picking any realizing pair
defines a single ring-valued score per length. -/
theorem equal_norms (A : Finset Plane) (rho : R →+* F) (onto : Function.Surjective rho)
    (two_ne : (2:R) ≠ 0) (kernel_two : ∀ a, rho a = 0 → ∃ c, a=2*c)
    (separated : ∀ a : R, (∀ k : Nat, (2:R)^k ∣ a) → a=0)
    (z : Plane → R × R) (nz : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → norm (z y) (z x) ≠ 0)
    (transfer : ∀ x ∈ A, ∀ y ∈ A, ∀ u ∈ A, ∀ v ∈ A, dist x y = dist u v →
      norm (z y) (z x) = norm (z v) (z u)) : A.card ≤ 2^(rareDistances A).card := by
  classical
  let realizes (d : ℝ) (p : A × A) := dist p.1.val p.2.val = d
  let score (d : ℝ) := if h : ∃ p, realizes d p then
    norm (z h.choose.2.val) (z h.choose.1.val) else 0
  refine model A rho onto two_ne kernel_two separated z ?_ score ?_
  · intro x hx y hy same
    by_contra ne
    exact nz x hx y hy ne (by simp [norm,same])
  · intro x hx y hy
    have h : ∃ p, realizes (dist x y) p := ⟨(⟨x,hx⟩,⟨y,hy⟩),rfl⟩
    simp only [score, dif_pos h]
    exact transfer _ h.choose.1.property _ h.choose.2.property _ hx _ hy h.choose_spec

/-- In a fraction field one common nonzero ring multiplier clears every
coordinate in the finite model. Its square multiplies all scores. -/
theorem fraction_model {L : Type*} [Field L] [Algebra R L] [IsFractionRing R L]
    (A : Finset Plane) (rho : R →+* F) (onto : Function.Surjective rho)
    (two_ne : (2:R) ≠ 0) (kernel_two : ∀ a, rho a = 0 → ∃ c, a=2*c)
    (separated : ∀ a : R, (∀ k : Nat, (2:R)^k ∣ a) → a=0)
    (p : Plane → L × L) (nz : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → norm (p y) (p x) ≠ 0)
    (transfer : ∀ x ∈ A, ∀ y ∈ A, ∀ u ∈ A, ∀ v ∈ A, dist x y = dist u v →
      norm (p y) (p x) = norm (p v) (p u)) : A.card ≤ 2^(rareDistances A).card := by
  classical
  let comp (j : A × Fin 2) : L := if j.2 = 0 then (p j.1.val).1 else (p j.1.val).2
  obtain ⟨b, clears⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) comp
  let inc := algebraMap R L
  let den := inc (b : R)
  have di : den ≠ 0 := by
    change algebraMap R L (b : R) ≠ 0
    intro h
    exact (mem_nonZeroDivisors_iff_ne_zero.mp b.property) ((IsFractionRing.injective R L) (h.trans (map_zero (algebraMap R L)).symm))
  have lifts (j : A × Fin 2) : ∃ q : R, inc q = den*comp j := by
    obtain ⟨q,hq⟩ := clears j
    exact ⟨q,by simpa only [inc,den,Algebra.smul_def] using hq⟩
  let z (x : Plane) : R × R := if h : x ∈ A then
    ((lifts (⟨x,h⟩,0)).choose,(lifts (⟨x,h⟩,1)).choose) else 0
  have coord (x : Plane) (hx : x ∈ A) :
      inc (z x).1 = den*(p x).1 ∧ inc (z x).2 = den*(p x).2 := by
    constructor
    · simpa [z,hx,comp] using (lifts (⟨x,hx⟩,0)).choose_spec
    · simpa [z,hx,comp] using (lifts (⟨x,hx⟩,1)).choose_spec
  have score (x : Plane) (hx : x ∈ A) (y : Plane) (hy : y ∈ A) :
      inc (norm (z y) (z x)) = den^2*norm (p y) (p x) := by
    simp only [norm,map_add,map_pow,map_sub,(coord x hx).1,(coord x hx).2,
      (coord y hy).1,(coord y hy).2]
    ring
  apply equal_norms A rho onto two_ne kernel_two separated z
  · intro x hx y hy ne zero
    have eq := score x hx y hy
    rw [zero,map_zero] at eq
    exact (mul_ne_zero (pow_ne_zero _ di) (nz x hx y hy ne)) eq.symm
  · intro x hx y hy u hu v hv same
    apply IsFractionRing.injective R L
    change inc _ = inc _
    rw [score x hx y hy,score u hu v hv,transfer x hx y hy u hu v hv same]

/-- The coordinate field needs a real embedding and an embedding into the
fraction field of a separated ring whose quotient by two is a field. The
residue field degree and the number of sites are unrestricted. -/
theorem shared_field {K L : Type*} [Field K] [Field L] [Algebra R L] [IsFractionRing R L]
    (A : Finset Plane) (rho : R →+* F) (onto : Function.Surjective rho)
    (two_ne : (2:R) ≠ 0) (kernel_two : ∀ a, rho a = 0 → ∃ c, a=2*c)
    (separated : ∀ a : R, (∀ k : Nat, (2:R)^k ∣ a) → a=0)
    (p : Plane → K × K) (real : K →+* ℝ) (localMap : K →+* L)
    (scale : ℝ) (nonzero : scale ≠ 0)
    (coordinates : ∀ x ∈ A, real (p x).1 = scale*x 0 ∧ real (p x).2 = scale*x 1) :
    A.card ≤ 2^(rareDistances A).card := by
  let z (x : Plane) := (localMap (p x).1,localMap (p x).2)
  have pull (x y : Plane) : norm (z y) (z x) = localMap (norm (p y) (p x)) := by
    simp only [norm,z,map_add,map_sub,map_pow]
  have score (x : Plane) (hx : x ∈ A) (y : Plane) (hy : y ∈ A) :
      real (norm (p y) (p x)) = scale^2*(dist x y)^2 := by
    change real (norm (p y) (p x)) = scale^2*sqDist x y
    rw [sqDist_coords]
    simp only [norm,map_add,map_pow,map_sub,(coordinates x hx).1,(coordinates x hx).2,
      (coordinates y hy).1,(coordinates y hy).2]
    ring
  apply fraction_model A rho onto two_ne kernel_two separated z
  · intro x hx y hy ne zero
    have az : localMap (norm (p y) (p x)) = localMap 0 := by rwa [←pull,map_zero]
    have eq := score x hx y hy
    rw [localMap.injective az,map_zero] at eq
    exact (mul_ne_zero (pow_ne_zero _ nonzero) (pow_ne_zero _ (dist_pos.mpr ne).ne')) eq.symm
  · intro x hx y hy u hu v hv same
    rw [pull,pull]
    apply congrArg localMap
    apply real.injective
    rw [score x hx y hy,score u hu v hv,same]

end Erdos132.ResiduePlane

#print axioms Erdos132.ResiduePlane.equal_norms
#print axioms Erdos132.ResiduePlane.fraction_model
#print axioms Erdos132.ResiduePlane.shared_field
