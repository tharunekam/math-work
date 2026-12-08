import QuantitativeSmallStepSharedFreiman
import OriginalDriftHorizon

namespace E138Regularity.Higher
open Finset OMA.AP4Counting
open scoped BigOperators

/-- The one-dimensional simultaneous Freiman model has an explicit
positive power of the *original prime*, a single positive ordinary
step of prescribed total drift, and an affine law on every genuine row. -/
theorem original_prime_shared_affine_rows {p : ℕ} [Fact p.Prime]
    {I : Type*} [Fintype I] {V : I → Type*} [∀ i, AddCommGroup (V i)]
    (A : I → Finset (ZMod p)) (nonempty : ∀ i, (A i).Nonempty)
    (f : ∀ i, ZMod p → V i)
    (laws : ∀ i, IsAddFreimanHom 6 (A i : Set (ZMod p)) Set.univ (f i))
    (r : I → ℕ) (rankPos : ∀ i, 1 ≤ r i)
    (dense : ∀ i, 1 ≤ density (A i)*(4:ℝ)^(r i)) :
    ∃ sets : I → Finset (AddChar (ZMod p) ℂ),
      (∀ i, (sets i).card ≤ ⌈128*(Real.log 2+
        ((4096*(r i)^2*(r i+2)^2 : ℕ) : ℝ)*Real.log (1/density (A i)))⌉₊) ∧
      ∀ (C : ℕ) (R ρ : ℝ), 0 < C → (4*C)^2 ≤ p → 1 ≤ R →
        ((∑ i, (sets i).card : ℕ) : ℝ) ≤ R → 0 < ρ → ρ ≤ 1 →
        (∀ i, ρ ≤ density (A i)/(8*max 1 ((sets i).card : ℝ))) →
        64*R*Real.log (64/ρ) ≤ Real.log (p:ℝ) →
        ∃ (q L : ℕ) (slope : ∀ i, V i),
          0 < q ∧ 0 < L ∧ (q:ZMod p) ≠ 0 ∧ C*(q*L) ≤ p ∧
          Real.exp (Real.log (p:ℝ)/(64*R)) ≤ (L:ℝ) ∧
          ∀ i (a : ZMod p), ∃ b : V i, ∀ j < L, a+j • (q:ZMod p) ∈ A i →
            f i (a+j • (q:ZMod p)) = b+j • slope i := by
  obtain ⟨sets, ranks, theoremAtHorizon⟩ :=
    quantitative_small_step_shared_freiman A nonempty f laws r rankPos dense
  refine ⟨sets, ranks, ?_⟩
  intro C R ρ Cp reserve RR rank ρpos ρone radius budget
  obtain ⟨large, small, fit, enough, transfer⟩ :=
    transfer_drift_horizon_log Cp reserve (lt_of_lt_of_le zero_lt_one RR) budget
  obtain ⟨q, L, slope, qp, lp, nz, span, width, rows⟩ :=
    theoremAtHorizon C (Nat.sqrt (p/C)) R ρ large small fit RR rank ρpos ρone radius enough
  exact ⟨q, L, slope, qp, lp, nz, span, transfer.trans width, rows⟩

end E138Regularity.Higher
