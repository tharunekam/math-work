import «reductions».«wp-hodge-conjecture.R2»

/-! Staged research candidate. Countable differentiable homogeneous lifts
suffice for the registered hyperplane bound. No native verdict.
The normalized-projector lift construction is a separate obligation. -/
namespace OMA.R_wp_hodge_conjecture_R2

open Set MeasureTheory

/-- Countable differentiable lift cover, with no immersion or chart inverse
hypothesis. The parameter dimension is k; smaller domains can be padded. -/
theorem smallSupport_of_countable_lifts_w863 {n k : ℕ}
    {Y : Set (HSpace n)} (hAlg : ProjAlg n Y)
    (U : ℕ → Set (HChartSpace k))
    (g : ℕ → HChartSpace k → (Fin (n + 1) → ℂ))
    (hU : ∀ a, IsOpen (U a))
    (hg : ∀ a, DifferentiableOn ℝ (g a) (U a))
    (hcover : ∀ y ∈ Y, ∃ a u, u ∈ U a ∧ g a u ≠ 0 ∧ projPt (g a u) = y) :
    SmallSupport n k Y := by
  classical
  let bad : Set (Fin (k + 1) → Fin (n + 1) → ℂ) :=
    ⋃ a : ℕ, ⋃ i : Fin (n + 1),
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

end OMA.R_wp_hodge_conjecture_R2
