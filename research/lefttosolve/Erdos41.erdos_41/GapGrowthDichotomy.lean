module
prelude
public import GapConcentrationZero

@[expose] public section
namespace Erdos41.GapGrowthDichotomy
open GapConcentrationZero

/-- An arbitrarily translated H+1-point interval contains at most H+1 positive gaps. -/
theorem trivial (A : Set Nat) (K H : Nat) : gaps A K H ≤ H+1 := by
  have bound := Set.ncard_le_ncard
    (Set.inter_subset_right : UnfoldedGapBanach.positiveGaps A ∩ Set.Icc K (K+H) ⊆ Set.Icc K (K+H))
    (Set.finite_Icc _ _)
  have eq : Set.Icc K (K+H) = (Finset.Icc K (K+H) : Finset Nat) := by ext; simp
  rw [eq,Set.ncard_coe_finset,Nat.card_Icc] at bound
  change (UnfoldedGapBanach.positiveGaps A ∩ Set.Icc K (K+H)).ncard ≤ H+1
  rw [eq]
  omega

/-- Any counterexample to the unrestricted real liminf must satisfy one simultaneous two-thirds
power bound for all lengths and starting positions of its positive gap spectrum. -/
theorem alternative (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A) :
    Filter.atTop.liminf (fun H : Nat => ((A ∩ Set.Icc 1 H).ncard : ℝ)/(H:ℝ)^(1/3:ℝ))=0 ∨
      ∃ C : Nat, ∀ K H : Nat, (gaps A K H)^3 ≤ C*(H+1)^2 := by
  classical
  by_cases zero : Filter.atTop.liminf (fun H : Nat =>
    ((A ∩ Set.Icc 1 H).ncard : ℝ)/(H:ℝ)^(1/3:ℝ))=0
  · exact Or.inl zero
  right
  have bounded : ¬ ∀ C n : Nat, ∃ H, n≤H ∧ ∃ K, C*H^2 < (gaps A K H)^3 := by
    intro rich
    exact zero (GapConcentrationZero.zero A B rich)
  push Not at bounded
  obtain ⟨C,n,cap⟩ := bounded
  refine ⟨C+n^3,?_⟩
  intro K H
  by_cases large : n≤H
  · have old := cap H large K
    exact old.trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2))
  · have g := trivial A K H
    have small := Nat.pow_le_pow_left (show gaps A K H≤n by omega) 3
    have d : 1≤(H+1)^2 := Nat.pow_pos (by omega)
    have m := Nat.mul_le_mul_left (C+n^3) d
    rw [Nat.mul_one] at m
    omega

end Erdos41.GapGrowthDichotomy
#print axioms Erdos41.GapGrowthDichotomy.alternative
