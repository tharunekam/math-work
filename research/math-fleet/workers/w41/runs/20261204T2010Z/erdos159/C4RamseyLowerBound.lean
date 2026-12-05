import C4IndependentCounting
import C4DegreeNormalization

/-! Recover the defining Ramsey property at the actual natural infimum. The
quadratic C₄-free independence bound supplies a finite witness in the defining
set, which is needed for Nat.sInf_mem. -/

namespace Erdos159DegreeNormalization

open SimpleGraph Finset Erdos159Research
open scoped Classical

/-- The bad-graph alternatives hold at an explicit finite Ramsey witness. -/
theorem c4_ramsey_witness (n : ℕ)
    (G : SimpleGraph (Fin (3*n + n.choose 2 + 1))) :
    (cycleGraph 4).IsContained G ∨ (completeGraph (Fin n)).IsContained Gᶜ := by
  classical
  by_cases h4 : (cycleGraph 4).IsContained G
  · exact Or.inl h4
  · right
    by_contra hi
    obtain ⟨I,hI⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := G)
    have hcl : Gᶜ.IsClique (I : Set _) := (SimpleGraph.isClique_compl (G := G)).mpr hI.isIndepSet
    have hlt := compl_clique_card_lt G hi hcl
    have ha : G.indepNum ≤ n := by
      rw [← hI.card_eq]
      exact hlt.le
    have hchoose := Nat.choose_le_choose 2 ha
    have hbound := indepNum_count_bound G h4
    simp only [Fintype.card_fin] at hbound
    omega

/-- Any C₄-free graph on m vertices with independence number less than n
lies strictly below the actual graph Ramsey number. -/
theorem bad_order_lt_graphRamsey {m n : ℕ} (G : SimpleGraph (Fin m))
    (h4 : ¬ (cycleGraph 4).IsContained G)
    (hi : ¬ (completeGraph (Fin n)).IsContained Gᶜ) :
    m < graphRamsey (cycleGraph 4) (completeGraph (Fin n)) := by
  classical
  let R := graphRamsey (cycleGraph 4) (completeGraph (Fin n))
  let B : Set ℕ := {k | ∀ H : SimpleGraph (Fin k),
    (cycleGraph 4).IsContained H ∨ (completeGraph (Fin n)).IsContained Hᶜ}
  have hB : B.Nonempty := ⟨3*n + n.choose 2 + 1,c4_ramsey_witness n⟩
  have hram : R ∈ B := Nat.sInf_mem hB
  by_contra! hle
  let f : Fin R ↪ Fin m := Fin.castLEEmb hle
  let H : SimpleGraph (Fin R) := G.comap f
  let emb : H ↪g G := SimpleGraph.Embedding.comap f G
  obtain hc | hk := hram H
  · exact h4 (hc.trans emb.isContained)
  · have fe : Hᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv emb
    exact hi (hk.trans fe.isContained)

/-- The exact root bound supplies the unrestricted triangle-free order bound,
with its real exponent preserved. -/
theorem uniform_of_erdos159 (h : type_of% @Erdos159.erdos_159) : UniformBound := by
  obtain ⟨ε,hε,C,hC⟩ := h
  refine ⟨ε,max 1 C,hε,le_max_left _ _,?_⟩
  intro n m G hn h4 _h3 hi
  have hlt := bad_order_lt_graphRamsey G h4 hi
  have horder : (m : ℝ) ≤ (graphRamsey (cycleGraph 4) (completeGraph (Fin n)) : ℝ) := by
    exact_mod_cast hlt.le
  exact (horder.trans (hC n hn)).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg n) _))

end Erdos159DegreeNormalization
