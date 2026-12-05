import SubfieldCuts
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace Erdos132.TwoFieldLoci

open Erdos132.PlanarGram

private def fieldSpace (K : Subfield ℝ) : Submodule K ℝ where
  carrier := (K : Set ℝ)
  zero_mem' := K.zero_mem
  add_mem' := K.add_mem
  smul_mem' a _ hx := K.mul_mem a.property hx

/-- Extend either the identity or the zero map on K to separate an outside
real scalar. The extensions have real values, which suffice for the loci. -/
theorem separating_maps (K : Subfield ℝ) {z : ℝ} (hz : z ∉ K) :
    (∃ L : ℝ →ₗ[K] ℝ, L 1 = 0 ∧ L z = 1) ∧
    (∃ L : ℝ →ₗ[K] ℝ, L 1 = 1 ∧ L z = 0) := by
  let P := fieldSpace K
  have out : z ∉ P := hz
  let e : P := ⟨1,K.one_mem⟩
  constructor
  · obtain ⟨L,hL,hzL⟩ := (0 : P →ₗ[K] ℝ).exists_extend_of_notMem out 1
    exact ⟨L, LinearMap.congr_fun hL e, hzL⟩
  · obtain ⟨L,hL,hzL⟩ := P.subtype.exists_extend_of_notMem out 0
    exact ⟨L, LinearMap.congr_fun hL e, hzL⟩

private theorem pull_scalar (K : Subfield ℝ) (L : ℝ →ₗ[K] ℝ)
    {a : ℝ} (ha : a ∈ K) (v : ℝ) : L (a*v) = a*L v :=
  L.map_smul (⟨a,ha⟩ : K) v

private theorem pull_constant (K : Subfield ℝ) (L : ℝ →ₗ[K] ℝ)
    {a : ℝ} (ha : a ∈ K) : L a = a * L 1 := by
  simpa only [mul_one] using pull_scalar K L ha 1

theorem map_sqDist (K : Subfield ℝ) (L : ℝ →ₗ[K] ℝ) (p x : Plane)
    (hx : ∀ i, x i ∈ K) :
    L (sqDist p x) = (x 0 ^ 2 + x 1 ^ 2) * L 1 -
      2 * (x 0 * L (p 0) + x 1 * L (p 1)) + L (p 0 ^ 2 + p 1 ^ 2) := by
  have expand : sqDist p x = (x 0 ^ 2 + x 1 ^ 2) -
      ((x 0 * p 0 + x 1 * p 1) + (x 0 * p 0 + x 1 * p 1)) +
      (p 0 ^ 2 + p 1 ^ 2) := by
    rw [sqDist_coords]
    ring
  rw [expand,map_add,map_sub,
    pull_constant K L (K.add_mem (K.pow_mem (hx 0) 2) (K.pow_mem (hx 1) 2)),
    map_add L (x 0 * p 0 + x 1 * p 1) (x 0 * p 0 + x 1 * p 1),
    map_add L (x 0 * p 0) (x 1 * p 1),pull_scalar K L (hx 0),pull_scalar K L (hx 1)]
  ring

/-- From a pin outside K², sites of K² whose squared distance is in K
are contained in one affine line. -/
theorem line_locus (K : Subfield ℝ) (p : Plane) (hout : ∃ i, p i ∉ K) :
    ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      ∀ x : Plane, (∀ i, x i ∈ K) → sqDist p x ∈ K → a*x 0 + b*x 1 = c := by
  obtain ⟨i,hi⟩ := hout
  obtain ⟨L,h1,hiL⟩ := (separating_maps K hi).1
  refine ⟨2*L (p 0),2*L (p 1),L (p 0 ^ 2 + p 1 ^ 2),?_,?_⟩
  · fin_cases i
    · left
      change L (p 0) = 1 at hiL
      rw [hiL]
      norm_num
    · right
      change L (p 1) = 1 at hiL
      rw [hiL]
      norm_num
  · intro x hx hsq
    have leftside := pull_constant K L hsq
    rw [map_sqDist K L p x hx, h1] at leftside
    linear_combination -leftside

/-- If the secondary squared scale lies outside K, the K² sites whose
squared distance from a fixed pin lies in scale*K occupy one circle level. -/
theorem circle_locus (K : Subfield ℝ) {scale : ℝ} (hout : scale ∉ K) (p : Plane) :
    ∃ a b c : ℝ, ∀ x : Plane, (∀ i, x i ∈ K) →
      (∃ k ∈ K, sqDist p x = scale*k) → (x 0-a)^2 + (x 1-b)^2 = c := by
  obtain ⟨L,h1,hscale⟩ := (separating_maps K hout).2
  refine ⟨L (p 0), L (p 1), (L (p 0))^2 + (L (p 1))^2 - L (p 0 ^ 2 + p 1 ^ 2), ?_⟩
  intro x hx
  rintro ⟨k,hk,heq⟩
  have leftside : L (sqDist p x) = 0 := by
    rw [heq,mul_comm scale k,pull_scalar K L hk,hscale,mul_zero]
  rw [map_sqDist K L p x hx,h1] at leftside
  linear_combination leftside

end Erdos132.TwoFieldLoci

#print axioms Erdos132.TwoFieldLoci.line_locus
#print axioms Erdos132.TwoFieldLoci.circle_locus
