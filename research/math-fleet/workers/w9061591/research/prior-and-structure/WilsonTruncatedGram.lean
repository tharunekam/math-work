import WilsonGramAlgebra
import WilsonLowSectors

namespace W9061591.MaxwellSectors
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open YangMills Maxwell
open scoped BigOperators

private theorem sector_one {g : GaugeGroup} (B : Coordinates g) : (1 : B.Pol) ∈ sector B 0 := by
  simpa only [map_one] using constant_mem B 0 1

private theorem pow_mem {g : GaugeGroup} (B : Coordinates g) {d : ℕ} {p : B.Pol}
    (hp : p ∈ sector B d) (k : ℕ) : p^k ∈ sector B (k*d) := by
  induction k with
  | zero => simpa only [pow_zero,Nat.zero_mul] using sector_one B
  | succ k h => simpa only [pow_succ,Nat.succ_mul] using mul_mem_sector B h hp

private theorem prod_mem {g : GaugeGroup} (B : Coordinates g) {ι : Type*}
    (s : Finset ι) (p : ι → B.Pol) (d : ι → ℕ) (h : ∀ i, p i ∈ sector B (d i)) :
    (∏ i ∈ s, p i) ∈ sector B (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty,Finset.sum_empty] using sector_one B
  | insert i s hi ih =>
    simpa only [Finset.prod_insert hi,Finset.sum_insert hi] using mul_mem_sector B (h i) ih

theorem truncated_maps_to {g : GaugeGroup} (B : Coordinates g) (k : ℕ) :
    MvPolynomial.restrictTotalDegree (Fin 6) ℂ k ≤
      (sector B (k*4)).comap (MvPolynomial.aeval (squareGram B)).toLinearMap := by
  classical
  unfold MvPolynomial.restrictTotalDegree
  rw [MvPolynomial.restrictSupport_eq_span]
  apply Submodule.span_le.mpr
  rintro y ⟨s,hs,rfl⟩
  change Finsupp.degree s ≤ k at hs
  change MvPolynomial.aeval (squareGram B) (MvPolynomial.monomial s (1 : ℂ)) ∈ _
  rw [MvPolynomial.aeval_monomial,map_one,one_mul]
  apply sector_mono B (Nat.mul_le_mul_right 4 hs)
  have hp := prod_mem B s.support (fun i => squareGram B i ^ s i) (fun i => s i * 4)
    (fun i => pow_mem B (squareGram_mem B i) (s i))
  simpa only [Finsupp.prod,Finsupp.degree_apply,Finset.sum_mul] using hp

noncomputable def truncateEmbedding {g : GaugeGroup} (B : Coordinates g) (k : ℕ) :
    MvPolynomial.restrictTotalDegree (Fin 6) ℂ k →ₗ[ℂ] sector B (k*4) :=
  ((MvPolynomial.aeval (squareGram B)).toLinearMap.comp
    (MvPolynomial.restrictTotalDegree (Fin 6) ℂ k).subtype).codRestrict _ (fun p => truncated_maps_to B k p.property)

theorem truncateEmbedding_injective {g : GaugeGroup} (B : Coordinates g) (hg : g.IsSimple) (k : ℕ) :
    Function.Injective (truncateEmbedding B k) := by
  intro p q h
  apply Subtype.ext
  apply (squareGram_independent B hg)
  exact congrArg Subtype.val h

theorem hierarchy_contains_six_variable_polynomials {g : GaugeGroup} {C : WilsonFamily g}
    (T : Hierarchy C) (hg : g.IsSimple) (hc : HasCurvatureFieldContent T) (k : ℕ) :
    ∃ L : MvPolynomial.restrictTotalDegree (Fin 6) ℂ k →ₗ[ℂ] T.Field (k*4), Function.Injective L := by
  obtain ⟨B,ranks⟩ := (curvature_iff_sector_rank T).mp hc
  have : FiniteDimensional ℂ (sector B (k*4)) := sector_finite B _
  let e := LinearEquiv.ofFinrankEq (sector B (k*4)) (T.Field (k*4)) (ranks _)
  exact ⟨e.toLinearMap.comp (truncateEmbedding B k),e.injective.comp (truncateEmbedding_injective B hg k)⟩

end W9061591.MaxwellSectors
