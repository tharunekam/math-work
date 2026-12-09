import Reduction.DensityBound
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! The number of short displacements actually used by a finite site set in
one translate of a separated additive subgroup. Each grain may have its own
subgroup and translate. Only finite sets of realized displacements are counted. -/

open Set Metric MeasureTheory EuclideanGeometry
open scoped BigOperators Classical

namespace W57.LocalDifferences

variable {E : Type*} [NormedAddCommGroup E]

/-- Distinct displacement vectors of length at most L between sites of X. -/
noncomputable def shortDifferences (X : Finset E) (L : ℝ) : Finset E := by
  classical
  exact ((X.product X).image (fun pq => pq.1 - pq.2)).filter (fun z => ‖z‖ ≤ L)

theorem mem_shortDifferences {X : Finset E} {L : ℝ} {z : E} :
    z ∈ shortDifferences X L ↔ (∃ p ∈ X, ∃ q ∈ X, p - q = z) ∧ ‖z‖ ≤ L := by
  classical
  constructor
  · intro hz
    obtain ⟨him,hn⟩ := Finset.mem_filter.mp hz
    obtain ⟨⟨p,q⟩,hpq,he⟩ := Finset.mem_image.mp him
    exact ⟨⟨p,(Finset.mem_product.mp hpq).1,q,(Finset.mem_product.mp hpq).2,he⟩,hn⟩
  · rintro ⟨⟨p,hp,q,hq,he⟩,hn⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨(p,q),Finset.mem_product.mpr ⟨hp,hq⟩,he⟩,hn⟩

/-- All realized differences of a coset belong to the subgroup. -/
theorem shortDifferences_mem_subgroup {X : Finset E} {L : ℝ} (G : AddSubgroup E) (o : E)
    (hX : ∀ p ∈ X, p - o ∈ G) {z : E} (hz : z ∈ shortDifferences X L) : z ∈ G := by
  obtain ⟨p,hp,q,hq,rfl⟩ := (mem_shortDifferences.mp hz).1
  simpa only [sub_sub_sub_cancel_right] using G.sub_mem (hX p hp) (hX q hq)

/-- Unit separation of the subgroup gives separation of the realized
increments, including increments that came from four different sites. -/
theorem separated_shortDifferences {X : Finset E} {L : ℝ} (G : AddSubgroup E) (o : E)
    (hX : ∀ p ∈ X, p - o ∈ G) (hG : ∀ z ∈ G, z ≠ 0 → 1 ≤ ‖z‖)
    {v w : E} (hv : v ∈ shortDifferences X L) (hw : w ∈ shortDifferences X L) (hne : v ≠ w) :
    1 ≤ dist v w := by
  rw [dist_eq_norm]
  exact hG (v-w) (G.sub_mem (shortDifferences_mem_subgroup G o hX hv)
    (shortDifferences_mem_subgroup G o hX hw)) (sub_ne_zero.mpr hne)

/-- The verified FP19 finite density estimate applies to any finite
separated collection in a centered radius-L disk in the Euclidean plane. -/
theorem plane_card_le_density (S : Finset ℝ²) {L : ℝ} (hL : 0 ≤ L)
    (hsep : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → 1 ≤ dist p q) (hball : ∀ p ∈ S, ‖p‖ ≤ L) :
    (S.card : ℝ) ≤ Real.pi / (2 * Real.sqrt 3) * (2 * L + 2)^2 := by
  have hd : diam (S : Set ℝ²) ≤ 2 * L := by
    apply diam_le_of_forall_dist_le (by linarith)
    intro x hx y hy
    rw [dist_eq_norm]
    linarith only [norm_sub_le x y,hball x hx,hball y hy]
  have hsq : (diam (S : Set ℝ²) + 2)^2 ≤ (2*L + 2)^2 :=
    (sq_le_sq₀ (by linarith only [show 0 ≤ diam (S : Set ℝ²) from diam_nonneg]) (by linarith)).mpr
      (by linarith only [hd])
  exact (E99.DensityBound.card_le_density_mul_sq S hsep).trans
    (mul_le_mul_of_nonneg_left hsq (by positivity))

private theorem disk_area (p : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball p r) = ENNReal.ofReal (r^2 * Real.pi) := by
  rw [Complex.volume_ball,ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow hr,
    ← NNReal.coe_real_pi,ENNReal.ofReal_coe_nnreal]

/-- The area of disjoint half-unit disks gives an explicit integer-scale
bound for complex increments, directly in the plane of diameter vectors. -/
theorem complex_card_le (S : Finset ℂ) {L : ℝ} (hL : 0 ≤ L)
    (hsep : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → 1 ≤ dist p q) (hball : ∀ p ∈ S, ‖p‖ ≤ L) :
    (S.card : ℝ) ≤ (2 * L + 1)^2 := by
  classical
  have hdis : (S : Set ℂ).PairwiseDisjoint (fun p => Metric.ball p (1/2)) := by
    intro p hp q hq hpq
    apply Metric.ball_disjoint_ball
    linarith only [hsep p hp q hq hpq]
  have hincl : (⋃ p ∈ S, Metric.ball p (1/2)) ⊆ Metric.ball (0 : ℂ) (L+1/2) := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨p,hp,hxp⟩ := hx
    have ht := dist_triangle x p 0
    rw [dist_zero_right p] at ht
    exact Metric.mem_ball.mpr (by linarith only [ht,Metric.mem_ball.mp hxp,hball p hp])
  have hm := measure_mono (μ := volume) hincl
  rw [MeasureTheory.measure_biUnion_finset hdis (fun _ _ => measurableSet_ball),
    disk_area (0 : ℂ) (show 0 ≤ L+1/2 by linarith)] at hm
  simp only [disk_area _ (show (0 : ℝ) ≤ 1/2 by norm_num),Finset.sum_const,nsmul_eq_mul,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hm
  have hre := (ENNReal.ofReal_le_ofReal_iff
    (show 0 ≤ (L+1/2)^2 * Real.pi by positivity)).mp hm
  have hscaled : (S.card : ℝ) * Real.pi ≤ (2*L+1)^2 * Real.pi := by
    nlinarith only [hre]
  exact (mul_le_mul_iff_of_pos_right Real.pi_pos).mp hscaled

/-- Explicit per-grain bound with a freely chosen subgroup and translate. -/
theorem shortDifferences_card {X : Finset ℂ} {L : ℝ} (hL : 0 ≤ L)
    (G : AddSubgroup ℂ) (o : ℂ) (hX : ∀ p ∈ X, p-o ∈ G)
    (hG : ∀ z ∈ G, z ≠ 0 → 1 ≤ ‖z‖) :
    ((shortDifferences X L).card : ℝ) ≤ (2*L+1)^2 :=
  complex_card_le _ hL (fun _ hp _ hq hne => separated_shortDifferences G o hX hG hp hq hne)
    (fun _ hp => (mem_shortDifferences.mp hp).2)

/-- Subgroups of different grains need no common lattice, basis, or
covolume. Increments that occur in multiple grains are counted just once. -/
theorem biUnion_shortDifferences_card {ι : Type*} (I : Finset ι)
    (X : ι → Finset ℂ) (G : ι → AddSubgroup ℂ) (o : ι → ℂ) {L : ℝ} (hL : 0 ≤ L)
    (hX : ∀ i ∈ I, ∀ p ∈ X i, p-o i ∈ G i)
    (hG : ∀ i ∈ I, ∀ z ∈ G i, z ≠ 0 → 1 ≤ ‖z‖) :
    ((I.biUnion (fun i => shortDifferences (X i) L)).card : ℝ) ≤ (I.card : ℝ) * (2*L+1)^2 := by
  classical
  have hc : (I.biUnion (fun i => shortDifferences (X i) L)).card ≤
      ∑ i ∈ I, (shortDifferences (X i) L).card := Finset.card_biUnion_le
  calc
    _ ≤ ∑ i ∈ I, ((shortDifferences (X i) L).card : ℝ) := by exact_mod_cast hc
    _ ≤ ∑ _i ∈ I, (2*L+1)^2 := Finset.sum_le_sum fun i hi =>
      shortDifferences_card hL (G i) (o i) (hX i hi) (hG i hi)
    _ = _ := by simp [nsmul_eq_mul]

#print axioms plane_card_le_density
#print axioms biUnion_shortDifferences_card

end W57.LocalDifferences
