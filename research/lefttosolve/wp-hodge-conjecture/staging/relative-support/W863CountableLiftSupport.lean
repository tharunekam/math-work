import «reductions».«wp-hodge-conjecture.R2»

/-! Staged research candidate. Countable differentiable homogeneous lifts
suffice for the registered hyperplane bound. No native verdict.
The projector-column lift adapter below avoids quotient differentiation. -/
namespace OMA.R_wp_hodge_conjecture_R2

open OMA.S_wp_hodge_conjecture
open Set MeasureTheory
open scoped BigOperators

/-- Countable differentiable lift cover, with no immersion or chart inverse
hypothesis. The parameter dimension is k; smaller domains can be padded. -/
theorem smallSupport_of_countable_lifts_w863 {n k : ℕ} {ι : Type*} [Countable ι]
    {Y : Set (HSpace n)} (hAlg : ProjAlg n Y)
    (U : ι → Set (HChartSpace k))
    (g : ι → HChartSpace k → (Fin (n + 1) → ℂ))
    (hU : ∀ a, IsOpen (U a))
    (hg : ∀ a, DifferentiableOn ℝ (g a) (U a))
    (hcover : ∀ y ∈ Y, ∃ a u, u ∈ U a ∧ g a u ≠ 0 ∧ projPt (g a u) = y) :
    SmallSupport n k Y := by
  classical
  let bad : Set (Fin (k + 1) → Fin (n + 1) → ℂ) :=
    ⋃ a : ι, ⋃ i : Fin (n + 1),
      (fun (M : Fin (k + 1) → Fin (n + 1) → ℂ) (j : Fin (k + 1)) (l : Fin (n + 1)) =>
        if l = i then
          -(∑ b : Fin n, M j (i.succAbove b) * g a (fun t : Fin k => M t.castSucc i) (i.succAbove b)) /
            g a (fun t : Fin k => M t.castSucc i) i
        else M j l) ''
      {M : Fin (k + 1) → Fin (n + 1) → ℂ | M (Fin.last k) i = 0 ∧
        (fun t : Fin k => M t.castSucc i) ∈ U a ∧ g a (fun t : Fin k => M t.castSucc i) i ≠ 0}
  have hbad : Measure.addHaar bad = 0 := by
    apply measure_iUnion_null
    intro a
    apply measure_iUnion_null
    intro i
    exact patch_image_null (hU a) (hg a) i
  have hproper : bad ≠ univ := by
    intro he
    rw [he] at hbad
    exact (NeZero.ne (Measure.addHaar (univ : Set (Fin (k + 1) → Fin (n + 1) → ℂ)))) hbad
  obtain ⟨L, hL⟩ := Set.nonempty_compl.mpr hproper
  refine ⟨hAlg, L, ?_⟩
  intro z hz hzY
  by_contra! hzero
  obtain ⟨a, u, hu, hw, he⟩ := hcover (projPt z) hzY
  obtain ⟨i, hi⟩ : ∃ i, g a u i ≠ 0 := by
    by_contra! hn
    exact hw (funext hn)
  apply hL
  exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨i, row_in_patch hu i hi L
    (fun j => dot_eq_zero_of_projPt_eq hw he.symm (L j) (hzero j))⟩⟩

/-- A nonzero column of the projector is already a homogeneous lift.
No normalization or differentiation of a quotient is needed. -/
theorem projector_column_lift_w863 {n : ℕ} {w : Fin (n + 1) → ℂ}
    (hw : w ≠ 0) :
    ∃ i : Fin (n + 1), (fun l => projPt w (l, i)) ≠ 0 ∧
      projPt (fun l => projPt w (l, i)) = projPt w := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! hn
    exact hw (funext hn)
  let a : ℂ := star (w i) / (∑ j, w j * star (w j))
  have ha : a ≠ 0 := div_ne_zero (star_ne_zero.mpr hi) (normSum_ne_zero' hw)
  have hc : (fun l => projPt w (l, i)) = a • w := by
    funext l
    simp only [projPt, Pi.smul_apply, smul_eq_mul, a, div_eq_mul_inv]
    ring
  refine ⟨i, ?_, ?_⟩
  · rw [hc]
    intro h
    apply mul_ne_zero ha hi
    have hh := congrFun h i
    simpa only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hh
  · rw [hc, projPt_smul w ha]

/-- The chart-cover criterion for maps directly into the ambient projector
space. Values outside Y need not be projectors. The column family is
differentiable on the original open domains, including where a column
vanishes; the incidence proof chooses a nonzero column at each covered point. -/
theorem smallSupport_of_countable_projector_charts_w863 {n k : ℕ}
    {ι : Type*} [Countable ι] {Y : Set (HSpace n)} (hAlg : ProjAlg n Y)
    (U : ι → Set (HChartSpace k)) (F : ι → HChartSpace k → HSpace n)
    (hU : ∀ a, IsOpen (U a))
    (hF : ∀ a, DifferentiableOn ℝ (F a) (U a))
    (hcover : ∀ y ∈ Y, ∃ a u, u ∈ U a ∧ F a u = y) :
    SmallSupport n k Y := by
  classical
  refine smallSupport_of_countable_lifts_w863 hAlg
    (fun p : ι × Fin (n + 1) => U p.1)
    (fun p u l => F p.1 u (l, p.2)) (fun p => hU p.1) ?_ ?_
  · intro p u hu
    apply DifferentiableAt.differentiableWithinAt
    have h := (hF p.1 u hu).differentiableAt ((hU p.1).mem_nhds hu)
    exact differentiableAt_pi.mpr (fun l => differentiableAt_pi.mp h (l, p.2))
  · intro y hy
    obtain ⟨a, u, hu, hAu⟩ := hcover y hy
    obtain ⟨E, hE, hY⟩ := hAlg
    obtain ⟨w, hw, he, _⟩ := (hY y).mp hy
    obtain ⟨i, hi, hp⟩ := projector_column_lift_w863 hw
    have hpoint : F a u = projPt w := hAu.trans (by first | exact he | exact he.symm)
    refine ⟨(a, i), u, hu, ?_, ?_⟩
    · change (fun l => F a u (l, i)) ≠ 0
      rw [hpoint]
      exact hi
    · change projPt (fun l => F a u (l, i)) = y
      rw [hpoint, hp]
      first | exact he | exact he.symm

end OMA.R_wp_hodge_conjecture_R2
