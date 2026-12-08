import OMAReductions.R_Erdos159_erdos_159_R2

/-! Transfer the registered degree-capped Ramsey hypothesis to a uniform order bound. -/

namespace Erdos159DegreeRescale

open SimpleGraph
open scoped Classical

private theorem complement_cliqueFree {m n : ℕ} {G : SimpleGraph (Fin m)}
    (h : ¬ (completeGraph (Fin n)).IsContained Gᶜ) : Gᶜ.CliqueFree n := by
  by_contra h'
  exact h (((Gᶜ).not_cliqueFree_iff_top_isContained n).mp h')

/-- A triangle-free graph with no independent set of size `n` has all degrees below `n`. -/
theorem degree_card_lt {m n : ℕ} {G : SimpleGraph (Fin m)}
    (ht : G.CliqueFree 3) (hi : ¬ (completeGraph (Fin n)).IsContained Gᶜ) (v : Fin m) :
    (Finset.univ.filter (G.Adj v)).card < n := by
  classical
  by_contra! hn
  obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq hn
  have hneighbor : G.IsIndepSet (G.neighborSet v) :=
    SimpleGraph.isIndepSet_neighborSet_of_triangleFree (G := G) ht v
  have hclique : Gᶜ.IsClique (s : Set (Fin m)) := by
    rw [isClique_compl]
    intro x hx y hy hne
    exact hneighbor (Finset.mem_filter.mp (hs hx)).2 (Finset.mem_filter.mp (hs hy)).2 hne
  exact complement_cliqueFree hi s ⟨hclique, hcard⟩

/-- Substituting `2*n` in the registered low-degree hypothesis removes the degree restriction. -/
theorem uniform_of_degree_capped (h : OMA.R_Erdos159_erdos_159_R2.H1) :
    ∃ ε A : ℝ, 0 < ε ∧ 1 ≤ A ∧
      ∀ (n m : ℕ) (G : SimpleGraph (Fin m)), 1 ≤ n →
        ¬ (cycleGraph 4).IsContained G → G.CliqueFree 3 →
        ¬ (completeGraph (Fin n)).IsContained Gᶜ →
        (m : ℝ) ≤ A * (n : ℝ) ^ (2 - ε) := by
  classical
  obtain ⟨ε, A, he, _, hbound⟩ := h
  refine ⟨ε, max 1 (A * (2 : ℝ) ^ (2 - ε)), he, le_max_left _ _, ?_⟩
  intro n m G hn h4 ht hi
  have hfree : Gᶜ.CliqueFree (2 * n) := (complement_cliqueFree hi).mono (by omega)
  have hi' : ¬ (completeGraph (Fin (2 * n))).IsContained Gᶜ :=
    fun hc => (((Gᶜ).not_cliqueFree_iff_top_isContained (2 * n)).mpr hc) hfree
  have hdeg (v : Fin m) : 2 * (Finset.univ.filter (G.Adj v)).card ≤ 2 * n :=
    Nat.mul_le_mul_left 2 (Nat.le_of_lt (degree_card_lt ht hi v))
  have hscale : ((2 * n : ℕ) : ℝ) ^ (2 - ε) = (2 : ℝ) ^ (2 - ε) * (n : ℝ) ^ (2 - ε) := by
    push_cast
    exact Real.mul_rpow (by norm_num) (Nat.cast_nonneg n)
  calc
    (m : ℝ) ≤ A * ((2 * n : ℕ) : ℝ) ^ (2 - ε) :=
      hbound (2 * n) m G (by omega) h4 ht hi' hdeg
    _ = (A * (2 : ℝ) ^ (2 - ε)) * (n : ℝ) ^ (2 - ε) := by rw [hscale, mul_assoc]
    _ ≤ max 1 (A * (2 : ℝ) ^ (2 - ε)) * (n : ℝ) ^ (2 - ε) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)

/-- The low-degree child implies its registered high-degree sibling. -/
theorem high_of_degree_capped (h : OMA.R_Erdos159_erdos_159_R2.H1) :
    OMA.R_Erdos159_erdos_159_R2.H2 := by
  obtain ⟨ε, A, he, hA, hbound⟩ := uniform_of_degree_capped h
  exact ⟨ε, A, he, hA, fun n m G hn h4 ht hi _ => hbound n m G hn h4 ht hi⟩

/-- The first child of R2 alone suffices for the exact upstream statement of Erdős 159. -/
theorem root_of_degree_capped (h : OMA.R_Erdos159_erdos_159_R2.H1) :
    type_of% @Erdos159.erdos_159 :=
  OMA.R_Erdos159_erdos_159_R2.main h (high_of_degree_capped h)

#print axioms Erdos159DegreeRescale.degree_card_lt
#print axioms Erdos159DegreeRescale.uniform_of_degree_capped
#print axioms Erdos159DegreeRescale.high_of_degree_capped
#print axioms Erdos159DegreeRescale.root_of_degree_capped

end Erdos159DegreeRescale
