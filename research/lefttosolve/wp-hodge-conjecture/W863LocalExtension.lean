import W863SimplexInterior
import W863SimplexSlice
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Glue local ambient smooth extensions of a vector-valued simplex to the
single globally smooth map required by the registration. Extendibility on
each neighborhood is required at boundary points as well as interior points. -/

namespace W863LocalExtension

open Set Filter
open scoped Topology Manifold ContDiff
open OMA.S_wp_hodge_conjecture W863SimplexInterior
local notation "Δᵃ" => OMA.S_wp_hodge_conjecture.stdSimplex

variable {A E F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Local ambient extensions of prescribed data on a closed subset of a real
finite-dimensional vector space glue globally. The target need not be
complete or finite dimensional. No independent continuity of the data is needed. -/
theorem extend_closed {C : Set A} (closed : IsClosed C) (f : C → E)
    (loc : ∀ x : C, ∃ U ∈ 𝓝 (x : A), ∃ g : A → E,
      ContDiffOn ℝ ∞ g U ∧ ∀ y : C, (y : A) ∈ U → g y = f y) :
    ∃ g : A → E, ContDiff ℝ ∞ g ∧ ∀ x : C, g x = f x := by
  classical
  let T (x : A) : Set E := if h : x ∈ C then {f ⟨x, h⟩} else univ
  have convex (x : A) : Convex ℝ (T x) := by
    by_cases hx : x ∈ C
    · simpa only [T, dif_pos hx] using convex_singleton (f ⟨x, hx⟩)
    · simpa only [T, dif_neg hx] using (convex_univ : Convex ℝ (univ : Set E))
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    𝓘(ℝ, A) (n := ⊤) convex (by
      intro x
      by_cases hx : x ∈ C
      · obtain ⟨U, hU, h, hd, he⟩ := loc ⟨x, hx⟩
        refine ⟨U, hU, h, hd.contMDiffOn, ?_⟩
        intro y hy
        by_cases hC : y ∈ C
        · simpa only [T, dif_pos hC, mem_singleton_iff] using he ⟨y, hC⟩ hy
        · simp only [T, dif_neg hC, mem_univ]
      · refine ⟨Cᶜ, closed.isOpen_compl.mem_nhds hx, fun _ => (0 : E), contMDiffOn_const, ?_⟩
        intro y hy
        simp only [T, dif_neg (show y ∉ C from hy), mem_univ])
  refine ⟨g, g.contMDiff.contDiff, fun x => ?_⟩
  simpa only [T, dif_pos x.property, mem_singleton_iff] using hg x.val

/-- Local criterion on the actual affine coordinates of the registered simplex,
including dimension zero and all facets. -/
theorem smoothSimplex_iff_local {j : ℕ} (s : Simplex j E) :
    IsSmoothSimplex s ↔
      ∀ x ∈ Δᵃ j, ∃ U ∈ 𝓝 x, ∃ g : Param j → E, ContDiffOn ℝ ∞ g U ∧
        ∀ t : BarySimplex j, affine t ∈ U → g (affine t) = s t := by
  constructor
  · rintro ⟨g, hg, he⟩ _ _
    exact ⟨univ, Filter.univ_mem, g, (contDiff_infty.mpr hg).contDiffOn, fun t _ => he t⟩
  · intro h
    let f : Δᵃ j → E := fun x => s (bary x.val x.property)
    obtain ⟨g, hg, he⟩ := extend_closed (W863SimplexSlice.closed_domain j) f (by
      intro x
      obtain ⟨U, hU, g, hd, agree⟩ := h x.val x.property
      refine ⟨U, hU, g, hd, ?_⟩
      intro y hy
      have ht : affine (bary y.val y.property) ∈ U := by
        simpa only [affine_bary] using hy
      simpa only [f, affine_bary] using agree (bary y.val y.property) ht)
    refine ⟨g, contDiff_infty.mp hg, fun t => ?_⟩
    simpa only [f, bary_affine] using he ⟨affine t, affine_mem t⟩

/-- Postcomposition only needs to be smooth on an ambient open neighborhood of
the simplex image. The target simplex is given explicitly, so no global
continuity or smoothness of the postcomposing function is implicit. -/
theorem smooth_of_comp_on_neighborhood {j : ℕ} (s : Simplex j E) (t : Simplex j F)
    (hs : IsSmoothSimplex s) (h : E → F) {V : Set E}
    (ho : IsOpen V) (hd : ContDiffOn ℝ ∞ h V) (inside : ∀ a, s a ∈ V)
    (agree : ∀ a, t a = h (s a)) : IsSmoothSimplex t := by
  obtain ⟨g, hg, he⟩ := hs
  have hg' : ContDiff ℝ ∞ g := contDiff_infty.mpr hg
  apply (smoothSimplex_iff_local t).mpr
  intro x hx
  have gx : g x ∈ V := by
    have eqn := he (bary x hx)
    change g (affine (bary x hx)) = _ at eqn
    rw [affine_bary] at eqn
    rw [eqn]
    exact inside _
  let U := g ⁻¹' V
  refine ⟨U, (ho.preimage hg'.continuous).mem_nhds gx, h ∘ g, hd.comp hg'.contDiffOn
    (fun _ hy => hy), ?_⟩
  intro a _
  exact (congrArg h (he a)).trans (agree a).symm

end W863LocalExtension
