import W863ConvexFilling

/-! In degree zero the boundary of a coned vertex is that vertex minus the
constant vertex at the cone point. The resulting augmentation characterizes
which supported zero-chains bound smoothly in a nonempty convex set. -/

namespace W863AugmentedCone

open OMA.S_wp_hodge_conjecture W863SimplexInterior W863SimplexFaces
  W863ConeCoordinates W863SmoothCone W863ConeChains
open scoped BigOperators

section Topological

variable (E : Type*) [TopologicalSpace E]

/-- The rational augmentation assigns coefficient one to each vertex. -/
noncomputable def augmentation : Chain 0 E →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun _ : Simplex 0 E => (1 : ℚ))

theorem augmentation_single (s : Simplex 0 E) (q : ℚ) :
    augmentation E (Finsupp.single s q) = q := by
  rw [augmentation, Finsupp.linearCombination_single, smul_eq_mul, mul_one]

theorem augmentation_eq_sum (c : Chain 0 E) :
    augmentation E c = ∑ s ∈ c.support, c s := by
  classical
  rw [augmentation, Finsupp.linearCombination_apply]
  change (∑ s ∈ c.support, c s • (1 : ℚ)) = _
  simp only [smul_eq_mul, mul_one]

/-- Every singular interval has one positive and one negative endpoint. -/
theorem augmentation_boundary (c : Chain 1 E) : augmentation E (boundary 0 c) = 0 := by
  have h : (augmentation E).comp (boundary 0) = 0 := by
    apply Finsupp.lhom_ext
    intro s q
    change augmentation E (boundary 0 (Finsupp.single s q)) = 0
    rw [boundary, Finsupp.linearCombination_single, map_smul, Fin.sum_univ_two, map_add,
      augmentation_single, augmentation_single]
    change q • (((-1 : ℚ)^0) + (-1 : ℚ)^1) = 0
    norm_num
  exact DFunLike.congr_fun h c

end Topological

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The barycentric simplex in degree zero is a singleton. -/
theorem smooth_vertex (s : Simplex 0 E) : IsSmoothSimplex s :=
  ⟨fun _ => s default, fun _ => contDiff_const,
    fun t => congrArg s (Subsingleton.elim default t)⟩

/-- The successor face of a coned vertex has mass zero and equals the apex. -/
theorem face_one (p : E) (s : Simplex 0 E) :
    simplexFace (cone p s) (1 : Fin 2) = ContinuousMap.const _ p := by
  apply ContinuousMap.ext
  intro t
  change cone p s (_root_.stdSimplex.map (0 : Fin 1).succ.succAbove t) = p
  apply cone_low
  change mass (affine (_root_.stdSimplex.map (0 : Fin 1).succ.succAbove t)) ≤ 1/2
  rw [affine_face_succ, mass_insert]
  norm_num

/-- The linear cone on a zero-chain with apex p. -/
noncomputable def vertexCone (p : E) : Chain 0 E →ₗ[ℚ] Chain 1 E :=
  coneChain (fun {r} (s : Simplex r E) => cone p s) 0

theorem boundary_vertexCone (p : E) (c : Chain 0 E) :
    boundary 0 (vertexCone p c) =
      c - Finsupp.single (ContinuousMap.const _ p) (augmentation E c) := by
  have faces (s : Simplex 0 E) :
      (∑ i : Fin 2, Finsupp.single (simplexFace (cone p s) i) ((-1 : ℚ)^i.val)) =
        Finsupp.single s 1 - Finsupp.single (ContinuousMap.const _ p) 1 := by
    rw [Fin.sum_univ_two, face_zero p s (smooth_vertex s), face_one, sub_eq_add_neg]
    change Finsupp.single s ((-1 : ℚ)^0) +
      Finsupp.single (ContinuousMap.const _ p) ((-1 : ℚ)^1) = _
    rw [pow_zero, pow_one, Finsupp.single_neg]
  have h : (boundary 0).comp (vertexCone p) =
      LinearMap.id - (Finsupp.lsingle (ContinuousMap.const _ p)).comp (augmentation E) := by
    apply Finsupp.lhom_ext
    intro s q
    change boundary 0 (coneChain (fun {r} (a : Simplex r E) => cone p a) 0
      (Finsupp.single s q)) = Finsupp.single s q -
        Finsupp.single (ContinuousMap.const _ p) (augmentation E (Finsupp.single s q))
    rw [coneChain_single, augmentation_single, boundary, Finsupp.linearCombination_single, faces]
    simp only [smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one]
  exact DFunLike.congr_fun h c

/-- A supported zero-chain on a nonempty convex set has a supported smooth
filling precisely when its rational coefficients sum to zero. -/
theorem smooth_filling_iff {X : Set E} (conv : Convex ℝ X) (p : E) (hp : p ∈ X)
    (c : Chain 0 E) (inside : ChainIn X c) :
    (∃ b : Chain 1 E, ChainIn X b ∧ IsSmoothChain b ∧ boundary 0 b = c) ↔
      augmentation E c = 0 := by
  constructor
  · rintro ⟨b, _, _, rfl⟩
    exact augmentation_boundary E b
  · intro hc
    have generators (t : Simplex 1 E) (ht : vertexCone p c t ≠ 0) :
        IsSmoothSimplex t ∧ ∀ u, t u ∈ X := by
      obtain ⟨s, hs, rfl⟩ := mem_coneChain_support
        (fun {r} (a : Simplex r E) => cone p a) c (Finsupp.mem_support_iff.mpr ht)
      exact ⟨smooth_cone p s, stays_in conv p hp s (smooth_vertex s)
        (inside s (Finsupp.mem_support_iff.mp hs))⟩
    refine ⟨vertexCone p c, fun t ht => (generators t ht).2,
      fun t ht => (generators t ht).1, ?_⟩
    rw [boundary_vertexCone, hc, Finsupp.single_zero, sub_zero]

end W863AugmentedCone
