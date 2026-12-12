import W863LocalExtension

/-! Glue smooth local solutions of affine constraints, without choosing a
global retraction or demanding a smooth family of constraint maps. -/
namespace W863AffineFormGlue

open Set Filter
open scoped Topology Manifold ContDiff

variable {A E F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The linear constraint at each point of a closed subset may vary
arbitrarily. Only local smooth solutions, not smoothness of the constraint
family itself, are needed for the global solution. -/
theorem extend_affine_constraints {C : Set A} (closed : IsClosed C)
    (L : C → E →ₗ[ℝ] F) (b : C → F)
    (loc : ∀ x : C, ∃ U ∈ 𝓝 (x : A), ∃ g : A → E,
      ContDiffOn ℝ ∞ g U ∧ ∀ y : C, (y : A) ∈ U → L y (g y) = b y) :
    ∃ g : A → E, ContDiff ℝ ∞ g ∧ ∀ x : C, L x (g x) = b x := by
  classical
  let T (x : A) : Set E := if h : x ∈ C then
    {v | L ⟨x, h⟩ v = b ⟨x, h⟩} else univ
  have convex (x : A) : Convex ℝ (T x) := by
    by_cases hx : x ∈ C
    · simp only [T, dif_pos hx]
      intro u hu v hv a c ha hc hac
      change L ⟨x, hx⟩ u = b ⟨x, hx⟩ at hu
      change L ⟨x, hx⟩ v = b ⟨x, hx⟩ at hv
      change L ⟨x, hx⟩ (a • u + c • v) = b ⟨x, hx⟩
      rw [map_add, map_smul, map_smul, hu, hv, ← add_smul, hac, one_smul]
    · simpa only [T, dif_neg hx] using (convex_univ : Convex ℝ (univ : Set E))
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    𝓘(ℝ, A) (n := ⊤) convex (by
      intro x
      by_cases hx : x ∈ C
      · obtain ⟨U, hU, h, hd, he⟩ := loc ⟨x, hx⟩
        refine ⟨U, hU, h, hd.contMDiffOn, ?_⟩
        intro y hy
        by_cases hC : y ∈ C
        · simpa only [T, dif_pos hC, mem_ofPred_eq] using he ⟨y, hC⟩ hy
        · simp only [T, dif_neg hC, mem_univ]
      · refine ⟨Cᶜ, closed.isOpen_compl.mem_nhds hx, fun _ => (0 : E),
          contMDiffOn_const, ?_⟩
        intro y hy
        simp only [T, dif_neg (show y ∉ C from hy), mem_univ])
  refine ⟨g, g.contMDiff.contDiff, fun x => ?_⟩
  simpa only [T, dif_pos x.property, mem_ofPred_eq] using hg x.val

end W863AffineFormGlue
