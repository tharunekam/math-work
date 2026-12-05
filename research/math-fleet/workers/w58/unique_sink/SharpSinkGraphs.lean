import SinkGraphExtremum
import WeightedSinkAttainment

/-! The natural-number extremal value in the canonical hypercube. -/

open SimpleGraph Finset
open scoped Classical BigOperators
open MathFleet.W58.SinkOutmap MathFleet.W58.WeightedSinkProfile MathFleet.W58.SinkGraphExtremum

namespace MathFleet.W58.SharpSinkGraphs

/-- Edge counts of actual cube subgraphs whose parity outmap is separating. -/
noncomputable def counts (m : ℕ) : Set ℕ :=
  {k | ∃ H : SimpleGraph (Fin m → Bool),
    H ≤ hypercube m ∧ Separates (fromGraph H) ∧ H.edgeSet.ncard = k}

theorem square_free_of_separating {m : ℕ} (H : SimpleGraph (Fin m → Bool))
    (hH : H ≤ hypercube m) (hs : Separates (fromGraph H)) : ¬ cycleGraph 4 ⊑ H := by
  simpa only [recover_graph H hH hs] using
    MathFleet.W58.SinkGraphBridge.graph_free (fromGraph H) hs

theorem greatest_of_uniform (n : ℕ)
    (h : ∃ F : Cube (Fin (n+1)) → Cube (Fin (n+1)), Separates F ∧
      (∑ i, (1 : ℝ) * rowTotal F i) =
        ∑ y : Cube (Fin (n+1)), |score (fun _ => 1) y|) :
    IsGreatest (counts (n+1)) ((n+1) * (2^n+n.choose (n/2)) / 2) := by
  obtain ⟨H, hH, hs, _, hE⟩ := exists_graph_of_uniform h
  have hlin : (2 : ℤ) * (H.edgeSet.ncard : ℤ) =
      ((n : ℤ)+1) * ((2 : ℤ)^n + (n.choose (n/2) : ℤ)) := by
    rw [pow_succ] at hE
    nlinarith only [hE]
  have hnat : 2 * H.edgeSet.ncard = (n+1) * (2^n+n.choose (n/2)) := by
    exact_mod_cast hlin
  have hcount : H.edgeSet.ncard = (n+1) * (2^n+n.choose (n/2)) / 2 := by omega
  constructor
  · exact ⟨H, hH, hs, hcount⟩
  · rintro k ⟨K, hK, hKS, rfl⟩
    rw [← hcount]
    have hupper := central_upper_of_separating_graph K hK hKS
    have hz : (K.edgeSet.ncard : ℤ) ≤ (H.edgeSet.ncard : ℤ) := by
      linarith only [hupper, hE]
    exact_mod_cast hz

/-- The all-face unique-sink class has this exact number of retained cube edges
at its maximum, in every positive dimension. -/
theorem exact_maximum (n : ℕ) :
    IsGreatest (counts (n+1)) ((n+1) * (2^n+n.choose (n/2)) / 2) := by
  apply greatest_of_uniform n
  exact MathFleet.W58.WeightedSinkAttainment.exists_weighted_max
    (Nat.zero_lt_succ n) (fun _ => 1)

#print axioms square_free_of_separating
#print axioms exact_maximum

end MathFleet.W58.SharpSinkGraphs
