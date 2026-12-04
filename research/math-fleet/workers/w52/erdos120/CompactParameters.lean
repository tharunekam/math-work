module

public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Algebra.Ring.Real

/-! Finite certificates for excluding affine copies on a compact set of parameters. -/

@[expose] public section

open Set

namespace Erdos120.CompactParameters

/-- Parameters for which at least one point of the input set misses the witness. -/
def excluded (A E : Set ℝ) : Set (ℝ × ℝ) :=
  ⋃ x ∈ A, {p | p.1 * x + p.2 ∉ E}

theorem mem_excluded_iff {A E : Set ℝ} {p : ℝ × ℝ} :
    p ∈ excluded A E ↔ ¬ (fun x => p.1 * x + p.2) '' A ⊆ E := by
  constructor
  · intro hp hs
    obtain ⟨x, hx, hm⟩ := mem_iUnion₂.mp hp
    exact hm (hs ⟨x, hx, rfl⟩)
  · intro hp
    by_contra he
    apply hp
    rintro _ ⟨x, hx, rfl⟩
    by_contra hm
    exact he (mem_iUnion₂.mpr ⟨x, hx, hm⟩)

theorem isOpen_excluded (A : Set ℝ) {E : Set ℝ} (hE : IsClosed E) :
    IsOpen (excluded A E) := by
  apply isOpen_biUnion
  intro x _
  exact hE.isOpen_compl.preimage ((continuous_fst.mul continuous_const).add continuous_snd)

/-- The same finite subset excludes every parameter in an open neighborhood of K. -/
theorem exists_finite_of_compact {A E : Set ℝ} {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hE : IsClosed E) (h : K ⊆ excluded A E) :
    ∃ F : Set ℝ, F ⊆ A ∧ F.Finite ∧ K ⊆ excluded F E := by
  let V (x : ℝ) : Set (ℝ × ℝ) := {p | p.1 * x + p.2 ∉ E}
  have hV (x : ℝ) : IsOpen (V x) := by
    have hc : Continuous (fun p : ℝ × ℝ => p.1 * x + p.2) :=
      (continuous_fst.mul continuous_const).add continuous_snd
    exact hE.isOpen_compl.preimage hc
  exact hK.elim_finite_subcover_image (b := A) (c := V) (fun x _ => hV x) h

theorem excludes_iff_finite {A E : Set ℝ} {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hE : IsClosed E) :
    (∀ p ∈ K, ¬ (fun x => p.1 * x + p.2) '' A ⊆ E) ↔
      ∃ F : Set ℝ, F ⊆ A ∧ F.Finite ∧ ∀ p ∈ K, ¬ (fun x => p.1 * x + p.2) '' F ⊆ E := by
  constructor
  · intro h
    obtain ⟨F, hFA, hfin, hFK⟩ := exists_finite_of_compact hK hE
      (fun p hp => mem_excluded_iff.mpr (h p hp))
    exact ⟨F, hFA, hfin, fun _ hp => mem_excluded_iff.mp (hFK hp)⟩
  · rintro ⟨F, hFA, _, h⟩ p hp hs
    exact h p hp ((image_mono hFA).trans hs)

/-- If every finite part of an input pattern fits somewhere in a common compact parameter
set, one parameter simultaneously fits the whole pattern. -/
theorem exists_copy_iff_finite {A E : Set ℝ} {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hE : IsClosed E) :
    (∃ p ∈ K, (fun x => p.1 * x + p.2) '' A ⊆ E) ↔
      ∀ F : Set ℝ, F ⊆ A → F.Finite → ∃ p ∈ K, (fun x => p.1 * x + p.2) '' F ⊆ E := by
  constructor
  · rintro ⟨p, hp, hsub⟩ F hFA _
    exact ⟨p, hp, (image_mono hFA).trans hsub⟩
  · intro h
    by_contra hn
    have hn' : ∀ p ∈ K, ¬ (fun x => p.1 * x + p.2) '' A ⊆ E :=
      fun p hp hs => hn ⟨p, hp, hs⟩
    obtain ⟨F, hFA, hfin, hF⟩ := (excludes_iff_finite hK hE).mp hn'
    obtain ⟨p, hp, hsub⟩ := h F hFA hfin
    exact hF p hp hsub

/-- On a compact parameter set, one finite certificate survives a uniform thickening of
both the witness and the parameter set. The two radii may be different. -/
theorem exists_robust_finite {A E : Set ℝ} {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hE : IsClosed E) (h : K ⊆ excluded A E) :
    ∃ (F : Set ℝ) (δ η : ℝ), F ⊆ A ∧ F.Finite ∧ 0 < δ ∧ 0 < η ∧
      Metric.cthickening η K ⊆ excluded F (Metric.cthickening δ E) := by
  let U (r : Set.Ioi (0 : ℝ)) := excluded A (Metric.cthickening r.1 E)
  let _ : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, show (0 : ℝ) < 1 from zero_lt_one⟩⟩
  have hcover : K ⊆ ⋃ r, U r := by
    intro p hp
    obtain ⟨x, hx, hmiss⟩ := mem_iUnion₂.mp (h hp)
    have hcl : p.1 * x + p.2 ∉ closure E := by rwa [hE.closure_eq]
    rw [Metric.closure_eq_iInter_cthickening] at hcl
    simp only [mem_iInter, not_forall] at hcl
    obtain ⟨r, hr, hrmiss⟩ := hcl
    exact mem_iUnion.mpr ⟨⟨r, hr⟩, mem_iUnion₂.mpr ⟨x, hx, hrmiss⟩⟩
  have hanti {r s : Set.Ioi (0 : ℝ)} (hrs : r ≤ s) : U s ⊆ U r := by
    intro p hp
    obtain ⟨x, hx, hm⟩ := mem_iUnion₂.mp hp
    exact mem_iUnion₂.mpr ⟨x, hx, fun hz => hm (Metric.cthickening_mono hrs E hz)⟩
  obtain ⟨r, hr⟩ := hK.elim_directed_cover U
    (fun _ => isOpen_excluded A Metric.isClosed_cthickening) hcover
    (fun r s => ⟨min r s, hanti (min_le_left _ _), hanti (min_le_right _ _)⟩)
  obtain ⟨F, hFA, hfin, hKF⟩ := exists_finite_of_compact hK Metric.isClosed_cthickening hr
  obtain ⟨η, hη, hthick⟩ := hK.exists_cthickening_subset_open
    (isOpen_excluded F Metric.isClosed_cthickening) hKF
  exact ⟨F, r, η, hFA, hfin, r.2, hη, hthick⟩

end Erdos120.CompactParameters

#print axioms Erdos120.CompactParameters.excludes_iff_finite
#print axioms Erdos120.CompactParameters.exists_copy_iff_finite
#print axioms Erdos120.CompactParameters.exists_robust_finite
