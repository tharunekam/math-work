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
    simp [small, bridge]
  · have different : ¬ (threshold t 0 =Θ[atTop] threshold t (1/4)) :=
      Erdos161Large.zero_not_theta_positive (by omega) (by norm_num)
    simp [small, triple, different]

end Erdos161Research

#print axioms Erdos161Research.classification_iff
