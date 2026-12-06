import W390RobustAverage
import W390DefectExpectation

/-! Keep the degree square and the positive flag correction from the defective six-slot bound. -/

noncomputable section

namespace W390RobustStability

open W251LocalEnergy W251SlotProducts W251ScoreExpectation W251Density W251Limit
open W251Sampling W251Symmetry W390RobustAverage

/-- Independent, ordered rooted edge probability. -/
def rootedDensity {n : ℕ} (G : Finset (Finset (Fin n))) (v : Fin n) : ℝ :=
  rootedEdgeMean (fun a b c => (hostEdge G a b c : ℝ)) v

/-- Second moment about five ninths (variance plus the squared global displacement). -/
def rootedEnergy {n : ℕ} (G : Finset (Finset (Fin n))) : ℝ :=
  mean (fun v => (rootedDensity G v - 5 / 9) ^ 2)

def correction {n : ℕ} (G : Finset (Finset (Fin n))) : ℝ :=
  extensionAverage 6 n (fun s => (sampleCorrection (complementBit G) s : ℝ))

/-- Ordered one-edge-quartet density under sampling with replacement. -/
def orderedDefect {n : ℕ} (G : Finset (Finset (Fin n))) : ℝ :=
  24 * ((W390.singleFour G).card : ℝ) / (n : ℝ)^4

/-- This is exactly the local penalty supplied by a six-vertex score certificate. -/
def LocalPenalty {n : ℕ} (G : Finset (Finset (Fin n))) : Prop :=
  ∀ s : Fin 6 → Fin n, (-10224 : ℝ) * ((W390.singleFour (W390Clone.pull s G)).card : ℝ) ≤
    720 * symmetrize (fun u => (sampleScore (complementBit G) u : ℝ)) s

private theorem rooted_complement_at {n : ℕ} (hn : 0 < n) (G : Finset (Finset (Fin n)))
    (v : Fin n) :
    rootedEdgeMean (fun a b c => (complementBit G a b c : ℝ)) v =
      1 - rootedDensity G v := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simp only [rootedDensity, rootedEdgeMean, complementBit_cast]
  rw [mean_sub (fun _ : Fin n × Fin n => (1 : ℝ)) _, mean_const]

private theorem product_identity {V : Type*} [Fintype V] [Nonempty V] (d : V → ℝ) :
    mean (fun v => ((1 - d v) - 4 / 9) * (1 - (1 - d v))) =
      (5 / 9) * (5 / 9 - mean d) - mean (fun v => (d v - 5 / 9)^2) := by
  have h : (fun v => ((1 - d v) - 4 / 9) * (1 - (1 - d v))) =
      (fun v => (5 / 9) * (5 / 9 - d v) - (d v - 5 / 9)^2) := by
    funext v
    ring
  rw [h, mean_sub, mean_scale, mean_sub (fun _ : V => (5 / 9 : ℝ)) d, mean_const]

/-- Exact expectation of the signed score, retaining both loss terms. -/
theorem score_loss_identity {n : ℕ} (hn : 0 < n) (G : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) :
    extensionAverage 6 n (fun s => (sampleScore (complementBit G) s : ℝ)) =
      40 * (5 / 9 - orderedEdgeProbability G) - 72 * rootedEnergy G - correction G := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hm : mean (rootedDensity G) = orderedEdgeProbability G := rooted_host_edge_mean G hG
  rw [score_average_eq n hn (complementBit G)]
  simp_rw [rooted_complement_at hn G]
  rw [product_identity, hm]
  unfold rootedEnergy correction
  ring

private theorem sq_mean_le {V : Type*} [Fintype V] [Nonempty V] (d : V → ℝ) (c : ℝ) :
    (mean d - c)^2 ≤ mean (fun v => (d v - c)^2) := by
  have h : (fun v => (d v - c)^2) =
      (fun v => ((d v - mean d)^2 + (2 * (mean d - c)) * d v) + (c^2 - (mean d)^2)) := by
    funext v
    ring
  have hv := mean_nonneg (fun v => (d v - mean d)^2) (fun v => sq_nonneg _)
  rw [h, mean_add, mean_add, mean_scale, mean_const]
  nlinarith only [hv]

/-- Degree stability and score correction at every positive host size. -/
theorem energy_bound {n : ℕ} (hn : 0 < n) (G : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) (localBound : LocalPenalty G) :
    orderedEdgeProbability G + (9 / 5) * rootedEnergy G + correction G / 40 ≤
      5 / 9 + (213 / 40) * orderedDefect G := by
  let b : (Fin 6 → Fin n) → ℝ := fun s => (W390.singleFour (W390Clone.pull s G)).card
  have h := average_penalty (fun s => (sampleScore (complementBit G) s : ℝ)) b localBound
  have hb : extensionAverage 6 n b = 15 * orderedDefect G := by
    rw [show extensionAverage 6 n b =
      15 * 24 * ((W390.singleFour G).card : ℝ) / (n : ℝ)^4 from
        W390DefectExpectation.mean_single_pull hn G hG]
    unfold orderedDefect
    ring
  rw [hb, score_loss_identity hn G hG] at h
  linarith only [h]

/-- Degree concentration follows uniformly even when the host order varies. -/
theorem rooted_energy_le {n : ℕ} (hn : 0 < n) (G : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) (localBound : LocalPenalty G) :
    rootedEnergy G ≤ (5 / 9) * (5 / 9 - orderedEdgeProbability G) +
      (71 / 24) * orderedDefect G := by
  have h := energy_bound hn G hG localBound
  have hc : 0 ≤ correction G := correction_average_nonneg n (complementBit G)
  linarith only [h, hc]

/-- Convex supersaturation: the squared global displacement can be retained as well. -/
theorem convex_density_bound {n : ℕ} (hn : 0 < n) (G : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) (localBound : LocalPenalty G) :
    (40 / 213) * (orderedEdgeProbability G - 5 / 9) +
      (24 / 71) * (orderedEdgeProbability G - 5 / 9)^2 ≤ orderedDefect G := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hm : mean (rootedDensity G) = orderedEdgeProbability G := rooted_host_edge_mean G hG
  have hj : (orderedEdgeProbability G - 5 / 9)^2 ≤ rootedEnergy G := by
    rw [← hm]
    exact sq_mean_le (rootedDensity G) (5 / 9)
  have he := rooted_energy_le hn G hG localBound
  linarith only [hj, he]

end W390RobustStability
