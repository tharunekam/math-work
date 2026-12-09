import Reduction.Core02
import W57NearUnitCaps

/-! The measure-preserving coordinate map and the planar isodiametric estimate used below
are from the pinned FP19 geometrical development. -/

open Set Metric MeasureTheory
open scoped ENNReal BigOperators

namespace W57.NearUnitLens

private theorem radius_pos_plane : 0 < radius := by unfold radius; positivity

theorem pair_coordinates (a b : EuclideanSpace ℝ (Fin 2)) :
    PairCoordinates volume a b := by
  obtain ⟨φ,hφ,_,hd,ha,hb,_⟩ := Erdos99.exists_coord_isometry a b a (rfl : dist a b = _)
  have hswap : MeasurePreserving Prod.swap (volume : Measure (ℝ × ℝ)) volume :=
    Measure.measurePreserving_swap
  refine ⟨Prod.swap ∘ φ,hswap.comp hφ,?_,?_,?_⟩
  · simp [ha]
  · simp [hb]
  · intro x y
    simpa only [Function.comp_apply,Prod.fst_swap,Prod.snd_swap,add_comm] using hd x y

theorem plane_pair_cost (a b : EuclideanSpace ℝ (Fin 2)) (hs : 1 ≤ dist a b)
    {δ : ℝ} (hδ : 1+δ ≤ 2*radius) :
    volume.real (ball a radius ∩ ball b radius) ≤
      mark (dist a b < 2*radius)*(unitLens-lensDrop δ) +
      mark (dist a b ≤ 1+δ)*lensDrop δ := by
  classical
  by_cases hm : dist a b < 2*radius
  · have h := intersection_le_lens volume (lt_of_lt_of_le zero_lt_one hs) hm.le
      (pair_coordinates a b) (pair_coordinates b a)
    have hv := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) h
    rw [ENNReal.toReal_ofReal (lens_nonneg hm.le)] at hv
    change volume.real (ball a radius ∩ ball b radius) ≤ lens (dist a b) at hv
    by_cases hc : dist a b ≤ 1+δ
    · have bound := lens_antitone hs
      rw [lens_one] at bound
      simp only [mark,if_pos hm,if_pos hc,one_mul]
      linarith only [hv,bound]
    · have bound := lens_antitone (le_of_not_ge hc)
      have hdiff := lens_difference δ
      rw [lens_one] at hdiff
      simp only [mark,if_pos hm,if_neg hc,one_mul,zero_mul,add_zero]
      linarith only [hv,bound,hdiff]
  · have hdi : Disjoint (ball a radius) (ball b radius) :=
      ball_disjoint_ball (by linarith only [le_of_not_gt hm])
    rw [Set.disjoint_iff_inter_eq_empty.mp hdi,measureReal_empty]
    by_cases hc : dist a b ≤ 1+δ
    · have heq : dist a b = 2*radius := le_antisymm (hc.trans hδ) (le_of_not_gt hm)
      have hnon : 0 ≤ lensDrop δ :=
        (mul_nonneg (Real.sqrt_nonneg _)
          (show 0 ≤ δ by linarith only [hs,hc])).trans (lensDrop_lower (by linarith only [hs,hc]))
      simpa [mark,hm,hc] using hnon
    · simp [mark,hm,hc]

theorem plane_disk_area (a : EuclideanSpace ℝ (Fin 2)) :
    volume.real (ball a radius) = Real.pi/3 := by
  change (volume (ball a radius)).toReal = _
  rw [EuclideanSpace.volume_ball_fin_two,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal radius_pos_plane.le,ENNReal.toReal_ofReal Real.pi_pos.le]
  have h : radius^2 = 1/3 := by
    unfold radius
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  rw [h]
  ring

theorem plane_union_ceiling (x : ℕ → EuclideanSpace ℝ (Fin 2)) {n : ℕ}
    (hn : 0 < n) {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ i < n, ∀ j < n, dist (x i) (x j) ≤ D) :
    volume.real (⋃ i ∈ Finset.range n, ball (x i) radius) ≤ Real.pi*(D+2*radius)^2/4 := by
  let K := ⋃ i ∈ Finset.range n, closedBall (x i) radius
  have hK : IsCompact K := (Finset.range n).finite_toSet.isCompact_biUnion
    (fun i _ => isCompact_closedBall (x i) radius)
  have hne : K.Nonempty := ⟨x 0,mem_iUnion₂.mpr
    ⟨0,Finset.mem_range.mpr hn,mem_closedBall_self radius_pos_plane.le⟩⟩
  have hdist (p : EuclideanSpace ℝ (Fin 2)) (hp : p ∈ K) (q) (hq : q ∈ K) :
      dist p q ≤ D+2*radius := by
    obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp hp
    obtain ⟨j,hj,hj'⟩ := mem_iUnion₂.mp hq
    have h := dist_triangle4 p (x i) (x j) q
    rw [dist_comm (x j) q] at h
    linarith only [h,mem_closedBall.mp hi',mem_closedBall.mp hj',
      hdiam i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)]
  have hu : (⋃ i ∈ Finset.range n, ball (x i) radius) ⊆ K :=
    iUnion₂_mono fun _ _ => ball_subset_closedBall
  have hv := (measure_mono (μ := volume) hu).trans
    (Erdos99.volume_le_of_isCompact hK hne (by linarith [radius_pos_plane]) hdist)
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hv
  rwa [ENNReal.toReal_ofReal (by positivity)] at ht

/-- Quantitative short edges for an actual finite prefix of one-separated planar sites.
Only the planar edge ceiling and cardinality-density comparison are inputs. -/
theorem plane_short_edges (x : ℕ → EuclideanSpace ℝ (Fin 2)) {n : ℕ}
    (hn : 0 < n) {D : ℝ} (hD : 160 ≤ D)
    (hsep : ∀ j < n, ∀ i < j, 1 ≤ dist (x i) (x j))
    (hdiam : ∀ i < n, ∀ j < n, dist (x i) (x j) ≤ D)
    (hdensity : Real.pi*D^2 ≤ 2*Real.sqrt 3*(n:ℝ))
    (hplan : pairCount n (fun i j => dist (x i) (x j) < 2*radius) ≤ 3*(n:ℝ)) :
    (47/19 : ℝ)*(n:ℝ) < pairCount n (fun i j => dist (x i) (x j) ≤ 1+8/D) := by
  have hpos : 0 < D := by linarith
  have ht : 8/D ≤ 1/20 := (div_le_iff₀ hpos).mpr (by linarith)
  have hr : (21/20 : ℝ) ≤ 2*radius := by
    unfold radius
    have hs : (63/40 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  have hc : 1+8/D ≤ 2*radius := by linarith
  have he := lens_difference (8/D)
  rw [lens_one] at he
  have hfar : 0 ≤ unitLens-lensDrop (8/D) := by linarith only [he,lens_nonneg hc]
  have harea := area_of_pair_bounds volume (fun i => ball (x i) radius)
    (fun _ => measurableSet_ball) (fun _ => measure_ball_lt_top.ne) n
    (fun i j => dist (x i) (x j) ≤ 1+8/D) (fun i j => dist (x i) (x j) < 2*radius) (8/D)
    (fun i _ => plane_disk_area (x i)) hplan hfar
    (fun j hj i hi => plane_pair_cost (x i) (x j) (hsep j hj i hi) hc)
  exact short_edges_gt_47_over_19 hD (by exact_mod_cast hn) hdensity
    (harea.trans (plane_union_ceiling x hn hpos.le hdiam))

#print axioms plane_short_edges

end W57.NearUnitLens
