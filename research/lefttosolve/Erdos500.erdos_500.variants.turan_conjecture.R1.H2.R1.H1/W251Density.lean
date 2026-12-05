import W251ScoreBounds
import W251Symmetry
import W251EdgeAverage

/-! # The finite density consequence of the six-vertex certificate

The conditional hypothesis below is a pointwise calculation on injective
six-tuples. The sampling, positivity, complementation and limit arguments are
uniform in the host hypergraph. -/

noncomputable section

namespace W251Density

open Filter W251Complement W251Limit W251Sampling W251Symmetry W251EdgeAverage
open W251ScoreExpectation W251ScoreBounds W251SlotProducts W251LocalEnergy

def hostEdge {n : ℕ} (H : Finset (Finset (Fin n))) (a b c : Fin n) : ℕ :=
  if ({a, b, c} : Finset (Fin n)) ∈ H then 1 else 0

theorem hostEdge_le_one {n : ℕ} (H : Finset (Finset (Fin n))) (a b c : Fin n) :
    hostEdge H a b c ≤ 1 := by
  unfold hostEdge
  split <;> decide

theorem rooted_host_edge_mean {n : ℕ} (H : Finset (Finset (Fin n)))
    (hH : H ⊆ Finset.univ.powersetCard 3) :
    mean (rootedEdgeMean (fun a b c => (hostEdge H a b c : ℝ))) = orderedEdgeProbability H := by
  rw [rooted_edge_average]
  have hi : (fun s : Fin 3 → Fin n => (hostEdge H (s 0) (s 1) (s 2) : ℝ)) =
      edgeIndicator H := by
    funext f
    rw [edgeIndicator_eq]
    unfold hostEdge
    split <;> norm_num
  rw [hi]
  exact average_edgeIndicator H hH

def CertificateNonnegative : Prop :=
  ∀ (n : ℕ) (H : Finset (Finset (Fin n))), H ⊆ Finset.univ.powersetCard 3 →
    AvoidsZeroThree H → ∀ s : Fin 6 → Fin n, Function.Injective s →
      0 ≤ symmetrize (fun u => (sampleScore (hostEdge H) u : ℝ)) s

/-- The ordered edge probability satisfies the finite loss 1239/(4n). -/
theorem ordered_lower_of_certificate {n : ℕ} (hn : 6 ≤ n) (H : Finset (Finset (Fin n)))
    (hH : H ⊆ Finset.univ.powersetCard 3)
    (hcert : ∀ s : Fin 6 → Fin n, Function.Injective s →
      0 ≤ symmetrize (fun u => (sampleScore (hostEdge H) u : ℝ)) s) :
    4 / 9 ≤ orderedEdgeProbability H + (1239 / 4) / (n : ℝ) := by
  have hn0 : 0 < n := by omega
  let _ : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  let e := hostEdge H
  let d := rootedEdgeMean (fun a b c => (e a b c : ℝ))
  have hs := with_replacement_lower hn hn0 (fun u => (sampleScore e u : ℝ))
    (-537) 289 0 (by norm_num) (sample_score_bounds e (hostEdge_le_one H)) hcert
  rw [score_average_eq n hn0 e] at hs
  have hc := correction_average_nonneg n e
  have hprod := edge_product_upper d
  have hmean : mean d = orderedEdgeProbability H := rooted_host_edge_mean H hH
  rw [← hmean]
  change 0 - (289 - (-537)) * ((Nat.choose 6 2 : ℝ) / (n : ℝ)) ≤
    72 * mean (fun v => (d v - 4 / 9) * (1 - d v)) -
    extensionAverage 6 n (fun s => (sampleCorrection e s : ℝ)) at hs
  rw [show (Nat.choose 6 2 : ℝ) = 15 by norm_num [Nat.choose]] at hs
  simp only [div_eq_mul_inv] at hs hprod ⊢
  linarith only [hs, hprod, hc]

theorem finite_lower_of_certificate (hc : CertificateNonnegative) : FiniteLower (1239 / 4) := by
  apply finiteLower_of_ordered
  intro n hn H hH ha
  exact ordered_lower_of_certificate hn H hH (hc n H hH ha)

/-- Registered five-ninths upper bound from the six-vertex certificate. -/
theorem upper_of_certificate (hc : CertificateNonnegative) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ G : Finset (Finset (Fin n)),
      G ⊆ Finset.univ.powersetCard 3 → ¬ G.ContainsCompleteHypergraph 3 4 →
      (∀ S : Finset (Fin n), S.card = 4 → (G.hypergraphInduce S).card ≠ 1) →
        (G.card : ℝ) ≤ (5 / 9 + ε) * (n.choose 3 : ℝ) :=
  upper_of_normalized_lower _ (finite_lower_of_certificate hc)

end W251Density
