import FormalConjectures.ErdosProblems.«99»
import Mathlib.Topology.Order.IntermediateValue

/-! Geometric ingredients for the two exterior sides of a straight-line plane graph. -/
open Set Metric

namespace W57.OuterDiameter

/-- A path of connected edge sets meets each intermediate projection level.
At a level of a compact drawing both the highest and the lowest points exist.
The drawing itself may contain further connected components. -/
theorem slice_extrema_of_reachable {P : Type*} [TopologicalSpace P]
    {K : Set P} (hK : IsCompact K) (R : P → P → Prop)
    (hlink : ∀ p q, R p q → ∃ C ⊆ K, IsPreconnected C ∧ p ∈ C ∧ q ∈ C)
    (x y : P → ℝ) (hx : Continuous x) (hy : Continuous y)
    {p q : P} (hp : p ∈ K) (hpq : Relation.ReflTransGen R p q)
    {t : ℝ} (ht : t ∈ Icc (x p) (x q)) :
    ∃ zhi ∈ K, x zhi = t ∧ ∃ zlo ∈ K, x zlo = t ∧
      ∀ z ∈ K, x z = t → y zlo ≤ y z ∧ y z ≤ y zhi := by
  have covers {v : P} (hv : Relation.ReflTransGen R p v) : Icc (x p) (x v) ⊆ x '' K := by
    induction hv with
    | refl =>
        intro s hs
        exact ⟨p, hp, le_antisymm hs.1 hs.2⟩
    | @tail u v _ huv ih =>
        intro s hs
        by_cases hsu : s ≤ x u
        · exact ih ⟨hs.1, hsu⟩
        · obtain ⟨C, hCK, hC, hu, hv⟩ := hlink u v huv
          exact image_mono hCK (hC.intermediate_value hu hv hx.continuousOn
            ⟨le_of_not_ge hsu, hs.2⟩)
  obtain ⟨z, hz, hz'⟩ := covers hpq ht
  let fiber := K ∩ {w | x w = t}
  have hnon : fiber.Nonempty := ⟨z, hz, hz'⟩
  have hcomp : IsCompact fiber := hK.inter_right (isClosed_eq hx continuous_const)
  obtain ⟨zhi, hhi, hmax⟩ := hcomp.exists_isMaxOn hnon hy.continuousOn
  obtain ⟨zlo, hlo, hmin⟩ := hcomp.exists_isMinOn hnon hy.continuousOn
  exact ⟨zhi, hhi.1, hhi.2, zlo, hlo.1, hlo.2, fun w hw hwt =>
    ⟨hmin (show w ∈ fiber from ⟨hw, hwt⟩), hmax (show w ∈ fiber from ⟨hw, hwt⟩)⟩⟩

/-- A point of the drawing at a generic projection belongs to the interior of
an edge, and its projection lies strictly between the two endpoint projections. -/
theorem open_edge_at_generic_projection {P E : Type*} [AddCommGroup P] [Module ℝ P]
    (V : Finset P) (edges : Finset E) (a b : E → P) (x : P →ᵃ[ℝ] ℝ)
    (hends : ∀ e ∈ edges, a e ∈ V ∧ b e ∈ V) {z : P}
    (hz : z ∈ (V : Set P) ∪ ⋃ e ∈ edges, segment ℝ (a e) (b e))
    (hgeneric : ∀ v ∈ V, x v ≠ x z) :
    ∃ e ∈ edges, z ∈ openSegment ℝ (a e) (b e) ∧
      (x z ∈ Ioo (x (a e)) (x (b e)) ∨ x z ∈ Ioo (x (b e)) (x (a e))) := by
  rcases hz with hzV | hzE
  · exact ((hgeneric z hzV) rfl).elim
  obtain ⟨e, he, hzseg⟩ := mem_iUnion₂.mp hzE
  have ha := hgeneric _ (hends e he).1
  have hb := hgeneric _ (hends e he).2
  have hbetween : x z ∈ uIcc (x (a e)) (x (b e)) := by
    rw [← segment_eq_uIcc, ← image_segment]
    exact mem_image_of_mem x hzseg
  refine ⟨e, he, mem_openSegment_of_ne_left_right (fun h => ha (congrArg x h))
    (fun h => hb (congrArg x h)) hzseg, ?_⟩
  rcases le_total (x (a e)) (x (b e)) with hab | hba
  · rw [uIcc_of_le hab] at hbetween
    exact Or.inl ⟨lt_of_le_of_ne hbetween.1 ha, lt_of_le_of_ne hbetween.2 hb.symm⟩
  · rw [uIcc_of_ge hba] at hbetween
    exact Or.inr ⟨lt_of_le_of_ne hbetween.1 hb, lt_of_le_of_ne hbetween.2 ha.symm⟩

/-- Each point of an open unit-direction ray missing the drawing belongs to an
unbounded complementary component. This applies to both vertical rays. -/
theorem ray_in_unbounded_component (K : Set ℂ) (z dir : ℂ) (hdir : ‖dir‖ = 1)
    (hfree : ∀ r : ℝ, 0 < r → z + (r : ℂ) * dir ∉ K) (s : ℝ) (hs : 0 < s) :
    ¬ Bornology.IsBounded (connectedComponentIn Kᶜ (z + (s : ℂ) * dir)) := by
  let f : ℝ → ℂ := fun r => z + (r : ℂ) * dir
  have hcont : Continuous f := by dsimp [f]; fun_prop
  have hcon : IsPreconnected (f '' Ioi 0) := isPreconnected_Ioi.image f hcont.continuousOn
  have hdis : f '' Ioi 0 ⊆ Kᶜ := by
    rintro _ ⟨r, hr, rfl⟩
    exact hfree r hr
  have hsub := hcon.subset_connectedComponentIn (show f s ∈ f '' Ioi 0 from
    mem_image_of_mem f hs) hdis
  intro hb
  obtain ⟨B, hB⟩ := hb.subset_closedBall (f s)
  let t : ℝ := s + |B| + 1
  have ht : 0 < t := by dsimp [t]; positivity
  have hu := hB (hsub (show f t ∈ f '' Ioi 0 from mem_image_of_mem f ht))
  have hdiff : f t - f s = ((t - s : ℝ) : ℂ) * dir := by dsimp [f]; push_cast; ring
  have hts : 0 < t - s := by dsimp [t]; linarith [abs_nonneg B]
  rw [mem_closedBall, dist_eq_norm, hdiff, norm_mul, hdir, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hts] at hu
  dsimp [t] at hu
  linarith [le_abs_self B]

end W57.OuterDiameter

#print axioms W57.OuterDiameter.slice_extrema_of_reachable
#print axioms W57.OuterDiameter.open_edge_at_generic_projection
#print axioms W57.OuterDiameter.ray_in_unbounded_component
