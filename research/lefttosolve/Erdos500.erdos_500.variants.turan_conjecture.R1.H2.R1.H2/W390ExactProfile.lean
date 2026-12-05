import W390NineOptimum
import W390UnequalHost

/-! Finite necessary bounds on the registered threshold from the exact distance polynomial. -/

namespace W390ExactProfile

open W390AnchoredWitness W390WeightedBoundary W390UnequalAttainment W390ObstructionScale
open W390Clone W390BlowupCounts

/-- The same host realizes both exact counts, including the minimum over all clean edits. -/
theorem host (q M : ℕ) (hq : 0 < q) (hM : q ≤ M) :
    ∃ G : Finset (Finset (Fin (3416*q+1277*M))), G ⊆ Finset.univ.powersetCard 3 ∧
      ¬ G.ContainsCompleteHypergraph 3 4 ∧ (W390.singleFour G).card = 454757198760*q^4 ∧
      IsLeast {n : ℕ | ∃ H : Finset (Finset (Fin (3416*q+1277*M))),
        H ⊆ Finset.univ.powersetCard 3 ∧ W390Structure.Clean H ∧
        n = (G \ H).card + (H \ G).card} (polynomial q M) := by
  obtain ⟨c, sizes, _, bad⟩ := W390UnequalHost.host_coloring q M hq (hq.trans_le hM)
  exact ⟨pull c witness, pull_uniform c witness, free_pull c witness witness_uniform witness_free,
    bad, W390NineOptimum.optimum c q M hq hM sizes⟩

theorem scaled (q M : ℕ) (hq : 0 < q) (hM : q ≤ M) :
    ScaledWitness (3416*q+1277*M) (454757198760*q^4) (polynomial q M) := by
  intro k hk
  obtain ⟨G, uniform, free, bad, minCost⟩ :=
    host (k*q) (k*M) (Nat.mul_pos hk hq) (Nat.mul_le_mul_left k hM)
  refine ⟨3416*(k*q)+1277*(k*M), by ring, G, uniform, free, bad.trans (by ring), ?_⟩
  intro H hH hc
  calc
    k^3*polynomial q M = polynomial (k*q) (k*M) := by unfold polynomial; ring
    _ ≤ _ := minCost.2 ⟨H, hH, hc, rfl⟩

/-- Every positive tolerance up to and including the limiting edit density obeys
the corresponding inequality on the one-edge quartet threshold. -/
theorem necessary (q M : ℕ) (hq : 0 < q) (hM : q ≤ M) (η δ : ℝ)
    (hη : 0 < η) (hδ : 0 ≤ δ) (valid : ValidAt η δ)
    (edit : η*((3416*q+1277*M : ℕ) : ℝ)^3 ≤ 6*(polynomial q M : ℝ)) :
    δ*((3416*q+1277*M : ℕ) : ℝ)^4 ≤ 24*454757198760*(q : ℝ)^4 := by
  have res := necessary_counts_endpoint (3416*q+1277*M) (454757198760*q^4) (polynomial q M)
    (by omega) (scaled q M hq hM) η δ hη hδ valid edit
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc] using res

/-- At about 5.208 percent edit tolerance, the admissible defect density is at most 2.251 percent. -/
theorem equal_scales (η δ : ℝ) (hη : 0 < η) (hδ : 0 ≤ δ) (valid : ValidAt η δ)
    (budget : η ≤ 5383250280/103359800557) :
    δ ≤ 10914172770240/485067544014001 := by
  have bound := necessary 1 1 (by decide) (by decide) η δ hη hδ valid (by
    norm_num [polynomial]
    linarith only [budget])
  norm_num at bound
  linarith only [bound]

/-- At about 2.300 percent edit tolerance, the admissible defect density is at most 0.01591 percent. -/
theorem tenfold (η δ : ℝ) (hη : 0 < η) (hδ : 0 ≤ δ) (valid : ValidAt η δ)
    (budget : η ≤ 12190242420/530064380357) :
    δ ≤ 682135798140/4289811030229201 := by
  have bound := necessary 1 10 (by decide) (by decide) η δ hη hδ valid (by
    norm_num [polynomial]
    linarith only [budget])
  norm_num at bound
  linarith only [bound]

end W390ExactProfile
