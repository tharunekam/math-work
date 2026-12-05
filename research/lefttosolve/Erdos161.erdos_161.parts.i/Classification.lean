import TOne
import TTwo
import Classes
import TripleCriterion
import LargeUniformity

/-! The classification of density pairs conditional on the open diagonal triple Ramsey bound.
This research theorem uses only the original threshold and the independently defined Ramsey number. -/

namespace Erdos161Research

open Filter Asymptotics Erdos161Classes

def quadraticRamseyBound : Prop :=
  ∃ C K : ℕ, ∀ k ≥ K, Combinatorics.hypergraphRamsey 3 k ≤ 2 ^ (C * (k + 1)) ^ 2

/-- All positive uniformities and all pairs of admissible densities; the one undecided
entry is the pair consisting of zero and a positive density in uniformity three. -/
theorem classification_iff {t : ℕ} (ht : 1 ≤ t) {α β : ℝ}
    (ha : α ∈ Set.Ico (0 : ℝ) (1/2)) (hb : β ∈ Set.Ico (0 : ℝ) (1/2)) :
    (threshold t α =Θ[atTop] threshold t β) ↔
      t ≤ 2 ∨ (α = 0 ↔ β = 0) ∨ (t = 3 ∧ quadraticRamseyBound) := by
  by_cases small : t ≤ 2
  · have classes : threshold t α =Θ[atTop] threshold t β := by
      rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl
      · exact Erdos161One.same_order α β
      · exact Erdos161Graph.graph_class ha.1 ha.2 hb.1 hb.2
    exact ⟨fun _ => Or.inl small, fun _ => classes⟩
  rw [Erdos161Classes.classify (by omega) ha hb]
  by_cases triple : t = 3
  · subst t
    have bridge : (threshold 3 0 =Θ[atTop] threshold 3 (1/4)) ↔ quadraticRamseyBound :=
      Erdos161TripleCriterion.mixed_pair_iff_quadratic_ramsey
    constructor
    · rintro (same | mixed)
      · exact Or.inr (Or.inl same)
      · exact Or.inr (Or.inr ⟨rfl, bridge.mp mixed⟩)
    · rintro (two | same | ⟨_, bound⟩)
      · exact (small two).elim
      · exact Or.inl same
      · exact Or.inr (bridge.mpr bound)
  · have different : ¬ (threshold t 0 =Θ[atTop] threshold t (1/4)) :=
      Erdos161Large.zero_not_theta_positive (by omega) (by norm_num)
    constructor
    · rintro (same | mixed)
      · exact Or.inr (Or.inl same)
      · exact (different mixed).elim
    · rintro (two | same | ⟨three, _⟩)
      · exact (small two).elim
      · exact Or.inl same
      · exact (triple three).elim

/-- The pointwise reduction written as the set equality used in the catalog. -/
theorem density_pair_set (t : ℕ) (ht : 1 ≤ t) :
    {p : ℝ × ℝ | p.1 ∈ Set.Ico (0 : ℝ) (1 / 2) ∧ p.2 ∈ Set.Ico (0 : ℝ) (1 / 2) ∧
      (fun n ↦ (Hypergraph.balancedColoringThreshold n t p.1 : ℝ)) =Θ[atTop]
        (fun n ↦ (Hypergraph.balancedColoringThreshold n t p.2 : ℝ))} =
    {p : ℝ × ℝ | p.1 ∈ Set.Ico (0 : ℝ) (1 / 2) ∧ p.2 ∈ Set.Ico (0 : ℝ) (1 / 2) ∧
      (t ≤ 2 ∨ (p.1 = 0 ↔ p.2 = 0) ∨ (t = 3 ∧ quadraticRamseyBound))} := by
  ext p
  constructor
  · rintro ⟨ha, hb, comparison⟩
    exact ⟨ha, hb, (classification_iff ht ha hb).mp comparison⟩
  · rintro ⟨ha, hb, h⟩
    exact ⟨ha, hb, (classification_iff ht ha hb).mpr h⟩

end Erdos161Research

#print axioms Erdos161Research.classification_iff

#print axioms Erdos161Research.density_pair_set
