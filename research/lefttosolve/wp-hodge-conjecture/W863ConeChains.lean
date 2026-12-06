import OMAStatements.S_wp_hodge_conjecture

/-! A face-compatible simplex cone fills positive-degree cycles. The hypotheses
on its faces and its image are needed only on the generators of the input
chain. The rational linear extension allows cancellation between generators. -/

namespace W863ConeChains

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

section Topological

variable {E : Type*} [TopologicalSpace E]
variable (cone : ∀ {j : ℕ}, Simplex j E → Simplex (j + 1) E)

/-- The rational linear extension of a cone on singular simplices. -/
noncomputable def coneChain (j : ℕ) : Chain j E →ₗ[ℚ] Chain (j + 1) E :=
  Finsupp.lmapDomain ℚ ℚ (fun s : Simplex j E => cone s)

theorem coneChain_single (j : ℕ) (s : Simplex j E) (a : ℚ) :
    coneChain cone j (Finsupp.single s a) = Finsupp.single (cone s) a :=
  Finsupp.mapDomain_single

/-- Cancellation in the linear extension can only remove simplices from the image. -/
theorem mem_coneChain_support {j : ℕ} (c : Chain j E) {t : Simplex (j + 1) E}
    (ht : t ∈ (coneChain cone j c).support) : ∃ s ∈ c.support, cone s = t := by
  classical
  exact Finset.mem_image.mp
    (Finsupp.mapDomain_support (f := fun s : Simplex j E => cone s) (s := c) ht)

/-- The face of index zero contributes the original simplex. Each successor
face has the opposite sign to its corresponding face before coning. -/
theorem boundary_cone_single (j : ℕ) (s : Simplex (j + 1) E)
    (first : simplexFace (cone s) 0 = s)
    (later : ∀ i : Fin (j + 2), simplexFace (cone s) i.succ = cone (simplexFace s i)) :
    boundary (j + 1) (coneChain cone (j + 1) (Finsupp.single s 1)) =
      Finsupp.single s 1 - coneChain cone j (boundary j (Finsupp.single s 1)) := by
  classical
  rw [coneChain_single]
  unfold boundary
  rw [Finsupp.linearCombination_single, one_smul, Finsupp.linearCombination_single, one_smul,
    map_sum, Fin.sum_univ_succ, first, Fin.val_zero, pow_zero]
  have tail :
      (∑ i : Fin (j + 2),
        Finsupp.single (simplexFace (cone s) i.succ) ((-1 : ℚ) ^ i.succ.val)) =
      -∑ i : Fin (j + 2),
        coneChain cone j (Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coneChain_single, later i, Fin.val_succ, pow_succ, mul_neg_one, ← Finsupp.single_neg]
  rw [tail, sub_eq_add_neg]

/-- The contraction identity on a chain only requires face compatibility on its support. -/
theorem boundary_cone_chain (j : ℕ) (c : Chain (j + 1) E)
    (first : ∀ s ∈ c.support, simplexFace (cone s) 0 = s)
    (later : ∀ s ∈ c.support, ∀ i : Fin (j + 2),
      simplexFace (cone s) i.succ = cone (simplexFace s i)) :
    boundary (j + 1) (coneChain cone (j + 1) c) =
      c - coneChain cone j (boundary j c) := by
  classical
  have decomp : (∑ s ∈ c.support, c s • Finsupp.single s (1 : ℚ)) = c := by
    conv_rhs => rw [← Finsupp.sum_single c]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  have onTerm (s : Simplex (j + 1) E) (hs : s ∈ c.support) :
      boundary (j + 1) (coneChain cone (j + 1) (c s • Finsupp.single s 1)) =
      c s • Finsupp.single s 1 - coneChain cone j (boundary j (c s • Finsupp.single s 1)) := by
    rw [map_smul, map_smul, boundary_cone_single cone j s (first s hs) (later s hs),
      smul_sub, map_smul, map_smul]
  conv_lhs => rw [← decomp]
  rw [map_sum, map_sum, Finset.sum_congr rfl onTerm, Finset.sum_sub_distrib, decomp,
    ← map_sum, ← map_sum, decomp]

end Topological

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (cone : ∀ {j : ℕ}, Simplex j E → Simplex (j + 1) E)

/-- A cone preserving smoothness and support fills every smooth supported cycle
in positive degree with a smooth chain supported in the same set. -/
theorem fill_smooth_cycle {j : ℕ} {X : Set E} (c : Chain (j + 1) E)
    (inside : ChainIn X c) (smooth : IsSmoothChain c) (cycle : IsCycle c)
    (first : ∀ s ∈ c.support, simplexFace (cone s) 0 = s)
    (later : ∀ s ∈ c.support, ∀ i : Fin (j + 2),
      simplexFace (cone s) i.succ = cone (simplexFace s i))
    (preserve : ∀ s : Simplex (j + 1) E, IsSmoothSimplex s → (∀ t, s t ∈ X) →
      IsSmoothSimplex (cone s) ∧ ∀ t, cone s t ∈ X) :
    ∃ b : Chain (j + 2) E, ChainIn X b ∧ IsSmoothChain b ∧ boundary (j + 1) b = c := by
  have supported (t : Simplex (j + 2) E) (ht : coneChain cone (j + 1) c t ≠ 0) :
      IsSmoothSimplex t ∧ ∀ u, t u ∈ X := by
    obtain ⟨s, hs, rfl⟩ := mem_coneChain_support cone c (Finsupp.mem_support_iff.mpr ht)
    exact preserve s (smooth s (Finsupp.mem_support_iff.mp hs))
      (inside s (Finsupp.mem_support_iff.mp hs))
  refine ⟨coneChain cone (j + 1) c, fun t ht => (supported t ht).2,
    fun t ht => (supported t ht).1, ?_⟩
  change boundary j c = 0 at cycle
  rw [boundary_cone_chain cone j c first later, cycle, map_zero, sub_zero]

end W863ConeChains
