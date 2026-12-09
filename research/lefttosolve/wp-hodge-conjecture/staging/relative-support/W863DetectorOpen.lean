import W863DetectorCut
import W863ProjectiveCompact
import Mathlib.Topology.Compactness.Compact

/-! Staged compact-tube argument: registered avoiding coefficient tuples
form an open set. A dense set of allowed first rows can then be met
without changing any of the tail rows. No density theorem is assumed proved. -/
namespace W863DetectorOpen

open Set Filter
open scoped Topology BigOperators
open OMA.S_wp_hodge_conjecture W863Avoidance W863ProjectiveCompact
open W863RegisteredHyperplane W863DetectorCut

/-- A compact family of strict open conditions stays valid on an open
neighborhood of the parameter. This formulation includes the empty family. -/
theorem isOpen_forall_mem_compact {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] {K : Set B}
    (hK : IsCompact K) {O : Set (A × B)} (hO : IsOpen O) :
    IsOpen {a : A | ∀ b ∈ K, (a,b) ∈ O} := by
  rw [isOpen_iff_mem_nhds]
  intro a ha
  have hprod : O ∈ (𝓝 a) ×ˢ (𝓝ˢ K) :=
    hK.mem_prod_nhdsSet_of_forall fun b hb => by
      rw [← nhds_prod_eq]
      exact hO.mem_nhds (ha b hb)
  obtain ⟨s,hs,t,ht,hst⟩ := Filter.mem_prod_iff.mp hprod
  refine Filter.mem_of_superset hs ?_
  intro a' ha' b hb
  exact hst ⟨ha', subset_of_mem_nhdsSet ht hb⟩

variable {n k : ℕ}

/-- The joint nonvanishing incidence relation is open in coefficients
and normalized homogeneous coordinates. -/
theorem isOpen_good_pairs :
    IsOpen {p : (Coeffs n k → ℂ) × (Fin (n+1) → ℂ) |
      ∃ j : Fin (k+1), (∑ i, p.1 (j,i) * p.2 i) ≠ 0} := by
  classical
  have e : {p : (Coeffs n k → ℂ) × (Fin (n+1) → ℂ) |
      ∃ j : Fin (k+1), (∑ i, p.1 (j,i) * p.2 i) ≠ 0} =
      ⋃ j : Fin (k+1), {p | (∑ i, p.1 (j,i) * p.2 i) ≠ 0} := by
    ext p
    simp
  rw [e]
  apply isOpen_iUnion
  intro j
  have hc : Continuous (fun p : (Coeffs n k → ℂ) × (Fin (n+1) → ℂ) =>
      ∑ i, p.1 (j,i) * p.2 i) := by fun_prop
  exact isOpen_ne hc continuous_const

/-- Avoidance on the compact normalized cone is equivalent to literal
registered avoidance on all nonzero representatives. -/
theorem avoids_iff_unit {X : Set (HSpace n)}
    (S : Set (MvPolynomial (Fin (n+1)) ℂ))
    (hom : ∀ p ∈ S, ∃ d : ℕ, p.IsHomogeneous d)
    (desc : ∀ x, x ∈ X ↔ ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x ∧
      ∀ p ∈ S, MvPolynomial.eval z p = 0)
    (u : Coeffs n k → ℂ) :
    Avoids X u ↔ ∀ z ∈ Metric.sphere 0 1 ∩ zeroLocus S,
      ∃ j : Fin (k+1), (∑ i, u (j,i) * z i) ≠ 0 := by
  have himage := unit_image S hom desc
  constructor
  · intro hu z hz
    have hn : ‖z‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using hz.1
    have hnz : z ≠ 0 := fun he => by simp [he] at hn
    apply hu z hnz
    rw [← himage]
    exact ⟨z,hz,rfl⟩
  · intro hu z hz hx
    have hm : projPt z ∈ projPt '' (Metric.sphere 0 1 ∩ zeroLocus S) := by
      rw [himage]
      exact hx
    obtain ⟨w,hw,he⟩ := hm
    have hn : ‖w‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using hw.1
    have hnz : w ≠ 0 := fun he' => by simp [he'] at hn
    obtain ⟨a,ha,hzw⟩ :=
      (OMA.R_wp_hodge_conjecture_R1.projPt_eq_iff hz hnz).mp he.symm
    obtain ⟨j,hj⟩ := hu w hw
    refine ⟨j, ?_⟩
    have scale : (∑ i, u (j,i) * z i) = a * ∑ i, u (j,i) * w i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hzw i]
      ring
    rw [scale]
    exact mul_ne_zero ha hj

/-- Exact registered avoidance is open, including on an empty variety.
No estimate of a uniform minimum is needed. -/
theorem isOpen_avoids {X : Set (HSpace n)} (hX : ProjAlg n X) :
    IsOpen {u : Coeffs n k → ℂ | Avoids X u} := by
  obtain ⟨S,hom,desc⟩ := hX
  let K : Set (Fin (n+1) → ℂ) := Metric.sphere 0 1 ∩ zeroLocus S
  have hK : IsCompact K :=
    (isCompact_sphere (0 : Fin (n+1) → ℂ) 1).inter_right (closed_zeroLocus S)
  have he : {u : Coeffs n k → ℂ | Avoids X u} =
      {u | ∀ z ∈ K, (u,z) ∈ {p : (Coeffs n k → ℂ) × (Fin (n+1) → ℂ) |
        ∃ j : Fin (k+1), (∑ i, p.1 (j,i) * p.2 i) ≠ 0}} := by
    ext u
    exact avoids_iff_unit S hom desc u
  rw [he]
  exact isOpen_forall_mem_compact hK isOpen_good_pairs

/-- Retain the original tail rows while meeting an arbitrary dense
constraint on the first hyperplane. Density is an explicit hypothesis. -/
theorem exists_first_row_in_dense {X : Set (HSpace n)} (hX : ProjAlg n X)
    (u : Coeffs n (k+1) → ℂ) (hu : Avoids X u)
    (G : Set (Fin (n+1) → ℂ)) (hG : Dense G) :
    ∃ c ∈ G, SmallSupport n k (section X c) ∧
      Avoids X (fun p : Coeffs n (k+1) => if p.1 = 0 then c p.2 else u p) := by
  classical
  let f : (Fin (n+1) → ℂ) → (Coeffs n (k+1) → ℂ) :=
    fun c p => if p.1 = 0 then c p.2 else u p
  have hf : Continuous f := by
    apply continuous_pi
    intro p
    by_cases hp : p.1 = 0
    · simpa only [f, if_pos hp] using
        (continuous_apply p.2 : Continuous (fun c : Fin (n+1) → ℂ => c p.2))
    · simpa only [f, if_neg hp] using
        (continuous_const : Continuous (fun _ : Fin (n+1) → ℂ => u p))
  let U := f ⁻¹' {v | Avoids X v}
  have hU : IsOpen U := (isOpen_avoids hX).preimage hf
  have hinit : f (fun i => u (0,i)) = u := by
    funext p
    rcases p with ⟨j,i⟩
    by_cases hj : j = 0 <;> simp [f,hj]
  have hne : U.Nonempty := ⟨fun i => u (0,i), by
    change Avoids X (f (fun i => u (0,i)))
    rw [hinit]
    exact hu⟩
  obtain ⟨c,hc,hgood⟩ := hG.exists_mem_open hU hne
  have havoid : Avoids X (f c) := hgood
  have hrow : (fun i => f c (0,i)) = c := by funext i; simp [f]
  refine ⟨c,hc, ?_,havoid⟩
  rw [← hrow]
  exact smallSupport_section_of_avoids hX (f c) havoid

end W863DetectorOpen
