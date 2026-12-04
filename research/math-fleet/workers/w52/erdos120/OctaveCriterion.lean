module

public import OctaveGluing
public import OctavePeriodization
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
open Set MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology

namespace Erdos120.OctaveGluing

/-- A compact positive-measure set has an affine enlargement whose complement in a given
centered open interval has arbitrarily small absolute mass. -/
theorem density_amplification {K : Set ℝ} (hK : IsCompact K) (hKpos : 0 < volume K)
    {R : ℝ} (hR : 0 < R) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ a b : ℝ, 0 < a ∧ volume (ball (0 : ℝ) R ∩ ((fun x => a * x + b) ⁻¹' Kᶜ)) < ε := by
  obtain ⟨b, hb, hlim⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hKpos.ne' (ae_restrict_of_ae
      (Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume hK.isClosed.measurableSet.compl))
  have hlim0 : Tendsto (fun r : ℝ =>
      volume (Kᶜ ∩ closedBall b r) / volume (closedBall b r)) (𝓝[>] 0) (𝓝 0) := by
    simpa [hb] using hlim
  let C := ENNReal.ofReal (2 * R)
  have hscaled : Tendsto (fun r : ℝ =>
      C * (volume (Kᶜ ∩ closedBall b r) / volume (closedBall b r))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using ((ENNReal.continuous_const_mul (a := C) (ENNReal.ofReal_ne_top)).tendsto 0).comp hlim0
  obtain ⟨r, hr, hsmall⟩ := (eventually_mem_nhdsWithin.and (hscaled.eventually_lt_const hε)).exists
  change 0 < r at hr
  let a := r / R
  have ha : 0 < a := div_pos hr hR
  let V := Kᶜ ∩ closedBall b r
  have hsub : ball (0 : ℝ) R ∩ ((fun x => a * x + b) ⁻¹' Kᶜ) ⊆ (fun x => a * x + b) ⁻¹' V := by
    rintro x ⟨hx, hxK⟩
    refine ⟨hxK, ?_⟩
    have hnorm : |x| < R := by simpa [mem_ball, Real.dist_eq] using hx
    change dist (a*x+b) b ≤ r
    rw [Real.dist_eq, add_sub_cancel_right, abs_mul, abs_of_pos ha]
    calc
      a * |x| ≤ a * R := mul_le_mul_of_nonneg_left hnorm.le ha.le
      _ = r := div_mul_cancel₀ _ hR.ne'
  have hmass : volume ((fun x : ℝ => a * x + b) ⁻¹' V) =
      ENNReal.ofReal |a⁻¹| * volume V := by
    change volume ((a * ·) ⁻¹' ((· + b) ⁻¹' V)) = _
    rw [Real.volume_preimage_mul_left ha.ne', measure_preimage_add_right]
  refine ⟨a, b, ha, (measure_mono hsub).trans_lt ?_⟩
  rw [hmass]
  have heq : ENNReal.ofReal |a⁻¹| = C / ENNReal.ofReal (2 * r) := by
    rw [abs_of_pos (inv_pos.mpr ha)]
    dsimp [C, a]
    rw [← ENNReal.ofReal_div_of_pos (by linarith : 0 < 2 * r)]
    congr 1
    field_simp
  rw [heq]
  simpa [V, Real.volume_closedBall, div_eq_mul_inv, mul_left_comm, mul_assoc, mul_comm] using hsmall

/-- A compact witness for a bounded pattern supplies arbitrarily small open holes for the
entire fixed parameter rectangle. -/
theorem cheap_bounded_parameter_holes {A K : Set ℝ} (hA : Bornology.IsBounded A)
    (hK : IsCompact K) (hKpos : 0 < volume K)
    (hav : ∀ s b : ℝ, s ≠ 0 → ¬ (fun x => s*x+b) '' A ⊆ K)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ U : Set ℝ, IsOpen U ∧ volume U < ε ∧
      ∀ s ∈ Icc (1 : ℝ) 2, ∀ b ∈ Icc (0 : ℝ) 1, ∃ x ∈ A, s*x+b ∈ U := by
  obtain ⟨M, hM, hMA⟩ := hA.exists_pos_norm_le
  let R := 2*M + 2
  have hR : 0 < R := by dsimp [R]; linarith
  obtain ⟨a, c, ha, hcost⟩ := density_amplification hK hKpos hR hε
  refine ⟨_, isOpen_ball.inter (hK.isClosed.isOpen_compl.preimage
    ((continuous_const.mul continuous_id).add continuous_const)), hcost, ?_⟩
  intro s hs b hb
  have hs' : 0 < s := lt_of_lt_of_le zero_lt_one hs.1
  obtain ⟨y, ⟨x, hx, rfl⟩, hKx⟩ := not_subset.mp (hav (a*s) (a*b+c) (mul_pos ha hs').ne')
  refine ⟨x, hx, ?_, ?_⟩
  · rw [mem_ball, Real.dist_eq, sub_zero]
    have hax : |x| ≤ M := hMA x hx
    calc
      |s*x+b| ≤ |s*x| + |b| := abs_add_le _ _
      _ = s * |x| + b := by rw [abs_mul, abs_of_pos hs', abs_of_nonneg hb.1]
      _ ≤ 2*M + 1 := add_le_add (mul_le_mul hs.2 hax (abs_nonneg _) (by norm_num)) hb.2
      _ < R := by dsimp [R]; linarith
  · change a*(s*x+b)+c ∉ K
    convert! hKx using 2
    ring


/-- A finite family of rational open intervals before periodization. -/
def rationalHoles (D : Finset (ℚ × ℚ)) : Set ℝ :=
  ⋃ d ∈ D, Ioo (d.1 : ℝ) (d.2 : ℝ)

theorem rationalHoles_open (D : Finset (ℚ × ℚ)) : IsOpen (rationalHoles D) :=
  isOpen_biUnion fun _ _ => isOpen_Ioo

/-- For a compact affine-parameter set, finitely many source points and rational intervals
inside the original holes suffice to certify every hit. -/
theorem finite_rational_subblocker {A U : Set ℝ} {K : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hK : IsCompact K) (hit : ∀ p ∈ K, ∃ x ∈ A, p.1*x+p.2 ∈ U) :
    ∃ (F : Finset ℝ) (D : Finset (ℚ × ℚ)), (F : Set ℝ) ⊆ A ∧ rationalHoles D ⊆ U ∧
      ∀ p ∈ K, ∃ x ∈ F, p.1*x+p.2 ∈ rationalHoles D := by
  classical
  let idx := {t : ℝ × (ℚ × ℚ) // t.1 ∈ A ∧ Ioo (t.2.1 : ℝ) (t.2.2 : ℝ) ⊆ U}
  let V (i : idx) : Set (ℝ × ℝ) :=
    (fun p : ℝ × ℝ => p.1*i.1.1+p.2) ⁻¹' Ioo (i.1.2.1 : ℝ) (i.1.2.2 : ℝ)
  have ho (i : idx) : IsOpen (V i) := isOpen_Ioo.preimage
    ((continuous_fst.mul continuous_const).add continuous_snd)
  have hcov : K ⊆ ⋃ i : idx, V i := by
    intro p hp
    obtain ⟨x, hx, hxin⟩ := hit p hp
    obtain ⟨B, hB, hpt, hBU⟩ := Real.isTopologicalBasis_Ioo_rat.exists_subset_of_mem_open hxin hU
    simp only [mem_iUnion, mem_singleton_iff] at hB
    obtain ⟨q, r, _, rfl⟩ := hB
    exact mem_iUnion.mpr ⟨⟨(x, q, r), hx, hBU⟩, hpt⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover V ho hcov
  refine ⟨t.image (fun i => i.1.1), t.image (fun i => i.1.2), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact i.2.1
  · intro y hy
    obtain ⟨d, hd, hy⟩ := mem_iUnion₂.mp hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
    exact i.2.2 hy
  · intro p hp
    obtain ⟨i, hi, hip⟩ := mem_iUnion₂.mp (ht hp)
    exact ⟨i.1.1, Finset.mem_image.mpr ⟨i, hi, rfl⟩,
      mem_iUnion₂.mpr ⟨i.1.2, Finset.mem_image.mpr ⟨i, hi, rfl⟩, hip⟩⟩


/-- For bounded real patterns, the original measurable positive-volume avoidance property
is equivalent to arbitrarily cheap finite rational blockers on a single fixed positive octave. -/
theorem bounded_avoidance_iff_finite_rational_octave_blockers
    {A : Set ℝ} (hA : Bornology.IsBounded A) :
    (∃ E : Set ℝ, MeasurableSet E ∧ 0 < volume E ∧
      ∀ s b : ℝ, s ≠ 0 → ¬ (fun x => s*x+b) '' A ⊆ E) ↔
    ∀ η : ℝ≥0, 0 < η → ∃ D : Finset (ℚ × ℚ),
      volume (Icc 0 1 ∩ periodization (rationalHoles D)) < η ∧
      ∀ s ∈ Icc (1 : ℝ) 2, ∀ b : ℝ, ∃ x ∈ A, s*x+b ∈ periodization (rationalHoles D) := by
  constructor
  · rintro ⟨E, hE, hpos, hav⟩ η hη
    obtain ⟨K, hKE, hK, hKpos⟩ := hE.exists_lt_isCompact hpos
    obtain ⟨U, hU, hcost, hit⟩ := cheap_bounded_parameter_holes hA hK hKpos
      (fun s b hs hsub => hav s b hs (hsub.trans hKE)) (ENNReal.coe_pos.mpr hη)
    let P := Icc (1 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1
    have hP : IsCompact P := isCompact_Icc.prod isCompact_Icc
    obtain ⟨F, D, hFA, hDU, hhit⟩ := finite_rational_subblocker hU hP
      (fun p hp => hit p.1 hp.1 p.2 hp.2)
    refine ⟨D, (periodization_cost (rationalHoles_open D).measurableSet).trans_lt
      ((measure_mono hDU).trans_lt hcost), periodize_hits ?_⟩
    intro s hs b hb
    obtain ⟨x, hx, hpoint⟩ := hhit (s,b) ⟨hs,hb⟩
    exact ⟨x, hFA hx, hpoint⟩
  · intro h
    have hcheap (η : ℝ≥0) (hη : 0 < η) : ∃ H : Set ℝ, IsOpen H ∧ UnitPeriodic H ∧
        volume (Icc 0 1 ∩ H) ≤ η ∧
        ∀ s ∈ Icc (1 : ℝ) 2, ∀ b : ℝ, ∃ x ∈ A, s*x+b ∈ H := by
      obtain ⟨D, hc, hh⟩ := h η hη
      exact ⟨_, periodization_open (rationalHoles_open D),
        fun _ hx k => periodization_invariant _ hx k, hc.le, hh⟩
    obtain ⟨E, _, hE, _, hpos, hav⟩ :=
      compact_witness_of_arbitrarily_cheap_periodic_octaves hcheap zero_lt_one le_rfl
    exact ⟨E, hE.isClosed.measurableSet, hpos, hav⟩

end Erdos120.OctaveGluing
#print axioms Erdos120.OctaveGluing.density_amplification
#print axioms Erdos120.OctaveGluing.cheap_bounded_parameter_holes

#print axioms Erdos120.OctaveGluing.finite_rational_subblocker
#print axioms Erdos120.OctaveGluing.bounded_avoidance_iff_finite_rational_octave_blockers
