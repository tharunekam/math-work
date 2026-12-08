import ActualOriginalHalfContraction
import ExpandedOriginalProbeNetwork

open scoped BigOperators
open Finset Classical

namespace E138Regularity.PhysicalProbeSampling

noncomputable def frozenOriginalHalf {V Z K : Type*} [Fintype V] [AddCommGroup V]
    [AddCommGroup Z] [AddCommGroup K] [DecidableEq K] {n : ℕ}
    (μ : Z × V → ℂ) (u : Fin n → Z) (z : Z) (q : Fin n → Z)
    (w : Fin n → V) (a : V →+ K) (b : K) (I : Finset K) : ℂ :=
  exactHalfEvaluation (fun v => μ (z,v)) (fun j v => μ (q j,v))
    (fun j v => μ (u j+z-q j,v)) w (fun v => (bandTriangle I (a v-b):ℂ))

/-- Exact contraction at fixed physical summand heights on both ends. The
common output tuple is summed only after both conditional rows are computed. -/
theorem frozen_original_probe_factorization {V Z K : Type*} [Fintype V] [AddCommGroup V]
    [AddCommGroup Z] [AddCommGroup K] [DecidableEq K] {n : ℕ}
    (μ : Z × V → ℂ) (u : Fin n → Z) (z t : Z) (q : Bool → Fin n → Z)
    (a : V →+ K) (b : K) (I : Finset K) :
    (∑ c : HiddenProbeSite n → V, (∏ j, μ (originalProbeHeights u z t q j,c j))*jointOriginalProbeTest a b I c)=
      ∑ w : Fin n → V, (∏ j, μ (u j,w j))*
        (∏ s : Bool, frozenOriginalHalf μ u (if s then z+t else z) (q s) w a b I) := by
  classical
  let Z₀ (s : Bool) := if s then z+t else z
  let P (w : Fin n → V) (s : Bool) := markedHalfIntegrand (fun v => μ (Z₀ s,v))
    (fun j v => μ (q s j,v)) (fun j v => μ (u j+Z₀ s-q s j,v)) w (fun v => (bandTriangle I (a v-b):ℂ))
  let U (w : Fin n → V) := ∏ j, μ (u j,w j)
  let f (w : Fin n → V) (d : Bool × OriginalHalfSite n → V) := U w*(∏ s : Bool, P w s (fun k => d (s,k)))
  have point (c : HiddenProbeSite n → V) :
      (∏ j, μ (originalProbeHeights u z t q j,c j))*jointOriginalProbeTest a b I c=
        f (fun j => c (Sum.inl j)) (fun k => c (Sum.inr k)) := by
    rw [joint_original_probe_test_values]
    simp only [f,U,P,Z₀,markedHalfIntegrand,HiddenProbeSite,OriginalHalfSite,
      Fintype.prod_sum_type,Fintype.prod_prod_type,Fintype.prod_bool,originalProbeHeights,
      sharedProbeSite,targetProbeSite,pairProbeSite,Bool.false_eq_true,if_false,if_true,prod_mul_distrib]
    ac_rfl
  have contract (w : Fin n → V) : (∑ d : Bool × OriginalHalfSite n → V, f w d)=
      U w*(∏ s : Bool, frozenOriginalHalf μ u (Z₀ s) (q s) w a b I) := by
    dsimp only [f]
    rw [←mul_sum,integrate_independent_original_rows]
    apply congrArg (fun c : ℂ => U w*c)
    apply prod_congr rfl
    intro s _
    exact evaluate_original_half_network _ _ _ _ _
  simp_rw [point]
  rw [split_original_label_blocks]
  exact sum_congr rfl (fun w _ => contract w)

noncomputable def integratedOriginalHalf {V Z K : Type*} [Fintype V] [AddCommGroup V]
    [Fintype Z] [AddCommGroup Z] [AddCommGroup K] [DecidableEq K] {n : ℕ}
    (μ : Z × V → ℂ) (u : Fin n → Z) (z : Z) (w : Fin n → V) (a : V →+ K) (b : K) (I : Finset K) : ℂ :=
  ∑ v : V, (μ (z,v))^2*((∏ j, 𝔼 y : Z, ∑ l : V, μ (y,l)*μ (u j+z-y,w j+v-l))*
    (bandTriangle I (a v-b):ℂ))

theorem average_frozen_original_half {V Z K : Type*} [Fintype V] [AddCommGroup V]
    [Fintype Z] [AddCommGroup Z] [AddCommGroup K] [DecidableEq K] {n : ℕ}
    (μ : Z × V → ℂ) (u : Fin n → Z) (z : Z) (w : Fin n → V) (a : V →+ K) (b : K) (I : Finset K) :
    (𝔼 q : Fin n → Z, frozenOriginalHalf μ u z q w a b I)=integratedOriginalHalf μ u z w a b I :=
  average_original_half_network (fun v => μ (z,v)) (fun _ y v => μ (y,v))
    (fun j y v => μ (u j+z-y,v)) w (fun v => (bandTriangle I (a v-b):ℂ))

/-- Simultaneously sampling all physical summand heights recovers a product
of two true convolution rows, with the original common labels still coupled. -/
theorem integrated_original_probe_factorization {V Z K : Type*} [Fintype V] [AddCommGroup V]
    [Fintype Z] [AddCommGroup Z] [AddCommGroup K] [DecidableEq K] {n : ℕ}
    (μ : Z × V → ℂ) (u : Fin n → Z) (z t : Z) (a : V →+ K) (b : K) (I : Finset K) :
    (𝔼 q : Bool → Fin n → Z, ∑ c : HiddenProbeSite n → V,
      (∏ j, μ (originalProbeHeights u z t q j,c j))*jointOriginalProbeTest a b I c)=
      ∑ w : Fin n → V, (∏ j, μ (u j,w j))*
        (∏ s : Bool, integratedOriginalHalf μ u (if s then z+t else z) w a b I) := by
  classical
  simp_rw [frozen_original_probe_factorization]
  rw [expect_sum_comm]
  apply sum_congr rfl
  intro w _
  rw [←mul_expect,mean_independent_original_summands]
  simp_rw [average_frozen_original_half]

end E138Regularity.PhysicalProbeSampling
