import W57NearUnitArea

open MeasureTheory Set Metric
open scoped Interval BigOperators ENNReal

namespace W57.NearUnitLens

private theorem radius_sq : radius^2 = 1/3 := by
  unfold radius
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

private theorem radius_pos : 0 < radius := by unfold radius; positivity

theorem lens_antitone : Antitone lens := by
  intro a b hab
  have hc : Continuous chord := by unfold chord; fun_prop
  have h := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) a b) (hc.intervalIntegrable (μ := volume) b (2*radius))
  have hz : 0 ≤ ∫ x in a..b, chord x :=
    intervalIntegral.integral_nonneg hab (fun _ _ => Real.sqrt_nonneg _)
  dsimp [lens]
  linarith only [h,hz]

theorem lens_nonneg {s : ℝ} (hs : s ≤ 2*radius) : 0 ≤ lens s :=
  intervalIntegral.integral_nonneg hs (fun _ _ => Real.sqrt_nonneg _)

private noncomputable def height (x : ℝ) := chord (2*x)/2

private noncomputable def cap (s : ℝ) : Set (ℝ × ℝ) :=
  regionBetween (fun x => -height x) height (Icc (s/2) radius)

private theorem height_cont : Continuous height := by
  unfold height chord
  fun_prop

private theorem cap_meas (s : ℝ) : MeasurableSet (cap s) :=
  measurableSet_regionBetween height_cont.neg.measurable height_cont.measurable measurableSet_Icc

/-- Fubini's theorem applied to the cap cut by the perpendicular bisector. -/
theorem cap_volume {s : ℝ} (hs : s ≤ 2*radius) :
    (volume : Measure (ℝ × ℝ)) (cap s) = ENNReal.ofReal (lens s/2) := by
  have hsr : s/2 ≤ radius := by linarith
  have hch : Continuous chord := by unfold chord; fun_prop
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := s/2) (b := radius)
    (f := fun x : ℝ => 2*x) (f' := fun _ : ℝ => 2) (g := chord)
    (fun x _ => by simpa using (hasDerivAt_id x).const_mul 2) continuousOn_const hch
  change (∫ x in s/2..radius, chord (2*x)*2) = ∫ x in 2*(s/2)..2*radius, chord x at hsub
  rw [show 2*(s/2) = s by ring, intervalIntegral.integral_mul_const] at hsub
  change _ = lens s at hsub
  have harea := volume_regionBetween_eq_integral (μ := (volume : Measure ℝ))
    (s := Icc (s/2) radius) height_cont.neg.integrableOn_Icc height_cont.integrableOn_Icc
    measurableSet_Icc (fun x _ => by
      change -height x ≤ height x
      have hx : 0 ≤ height x := by unfold height chord; positivity
      linarith)
  change ((volume : Measure ℝ).prod volume) (regionBetween (-height) height _) = _
  refine harea.trans (congrArg ENNReal.ofReal ?_)
  have heq : (height - (-height)) = fun x : ℝ => chord (2*x) := by
    funext x
    change height x - -height x = chord (2*x)
    unfold height
    ring
  rw [heq,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hsr]
  linarith only [hsub]

private theorem mem_cap_of_sq {s x y : ℝ} (hs : 0 < s)
    (hball : x^2+y^2 < radius^2)
    (hcloser : (x-s)^2+y^2 ≤ x^2+y^2) : (x,y) ∈ cap s := by
  have hx : s/2 ≤ x := by
    by_contra! h
    nlinarith only [mul_pos hs (show 0 < s-2*x by linarith),hcloser]
  have hx' : x ≤ radius := by
    by_contra! h
    nlinarith only [sq_lt_sq' (by linarith [radius_pos] : -x < radius) h,
      hball,sq_nonneg y]
  have hrad : 0 ≤ 4/3-(2*x)^2 := by nlinarith only [hball,radius_sq,sq_nonneg y]
  have hsq : (2*y)^2 < (chord (2*x))^2 := by
    rw [chord,Real.sq_sqrt hrad]
    nlinarith only [hball,radius_sq]
  have hsq' : |2*y|^2 < (chord (2*x))^2 := by
    rw [sq_abs]
    exact hsq
  have habs : |2*y| < chord (2*x) :=
    (sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp hsq'
  have ha := abs_lt.mp habs
  change x ∈ Icc (s/2) radius ∧ y ∈ Ioo (-height x) (height x)
  refine ⟨⟨hx,hx'⟩,?_,?_⟩ <;> unfold height <;> linarith only [ha.1,ha.2]

/-- For an ordered pair there is a volume-preserving coordinate map which sends its
first site to the origin and the second to the positive horizontal axis. -/
def PairCoordinates {E : Type*} [MetricSpace E] [MeasurableSpace E]
    (μ : Measure E) (a b : E) : Prop :=
  ∃ φ : E → ℝ × ℝ, MeasurePreserving φ μ volume ∧ φ a = (0,0) ∧ φ b = (dist a b,0) ∧
    ∀ x y, ((φ x).1-(φ y).1)^2+((φ x).2-(φ y).2)^2 = dist x y ^2

/-- A disk intersection is covered by its two congruent circular caps.
Only an upper bound is needed for the Bonferroni estimate. -/
theorem intersection_le_lens {E : Type*} [MetricSpace E] [MeasurableSpace E]
    (μ : Measure E) {a b : E} (hab : 0 < dist a b) (hcut : dist a b ≤ 2*radius)
    (ha : PairCoordinates μ a b) (hb : PairCoordinates μ b a) :
    μ (ball a radius ∩ ball b radius) ≤ ENNReal.ofReal (lens (dist a b)) := by
  let s := dist a b
  obtain ⟨φ,hφ,hφa,hφb,hdφ⟩ := ha
  obtain ⟨ψ,hψ,hψb,hψa,hdψ⟩ := hb
  have hcover : ball a radius ∩ ball b radius ⊆ φ ⁻¹' cap s ∪ ψ ⁻¹' cap s := by
    intro x hx
    have h1 := Metric.mem_ball.mp hx.1
    have h2 := Metric.mem_ball.mp hx.2
    have h1sq := (sq_lt_sq₀ dist_nonneg radius_pos.le).mpr h1
    have h2sq := (sq_lt_sq₀ dist_nonneg radius_pos.le).mpr h2
    by_cases he : dist x b ≤ dist x a
    · left
      have hpp := hdφ x a
      have hqq := hdφ x b
      rw [hφa] at hpp
      rw [hφb] at hqq
      simp only [sub_zero] at hpp hqq
      apply mem_cap_of_sq hab
      · linarith only [hpp,h1sq]
      · linarith only [hqq,hpp,(sq_le_sq₀ dist_nonneg dist_nonneg).mpr he]
    · right
      have hpp := hdψ x b
      have hqq := hdψ x a
      rw [hψb] at hpp
      rw [hψa,dist_comm b a] at hqq
      simp only [sub_zero] at hpp hqq
      apply mem_cap_of_sq hab
      · linarith only [hpp,h2sq]
      · linarith only [hqq,hpp,(sq_le_sq₀ dist_nonneg dist_nonneg).mpr (le_of_not_ge he)]
  have hcap := cap_volume hcut
  have hz := lens_nonneg hcut
  calc
    _ ≤ μ (φ ⁻¹' cap s ∪ ψ ⁻¹' cap s) := measure_mono hcover
    _ ≤ μ (φ ⁻¹' cap s) + μ (ψ ⁻¹' cap s) := measure_union_le _ _
    _ = (volume : Measure (ℝ × ℝ)) (cap s) + volume (cap s) := by
      rw [hφ.measure_preimage (cap_meas s).nullMeasurableSet,
        hψ.measure_preimage (cap_meas s).nullMeasurableSet]
    _ = _ := by
      dsimp [s]
      rw [hcap,← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 1
      ring

#print axioms cap_volume
#print axioms intersection_le_lens

end W57.NearUnitLens
