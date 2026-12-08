module
public import IntrinsicBand

@[expose] public section
namespace OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3_H1_R1

def H2 : Prop :=
  ∀ b : ℕ → ℕ,
    (∀ i j x y : ℕ, 0 < i → 0 < j → 0 < b i → 0 < b j →
      (x = b i ∨ x = b i + i) → (y = b j ∨ y = b j + j) →
      x < y → b (y - x) = x) →
    ∀ m M U : ℕ, ∃ N ≥ U,
      let S := ∑ i ∈ Finset.Icc 1 N, Nat.sqrt (N / b i)
      m * S < N ∨ M * N < S
end OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3_H1_R1

namespace Erdos1191.CriticalReduction
open EndpointTriangle

/-- Every rational subinterval of [1,2] contains a positive lower fraction
of genuine gap labels whose smaller endpoint lies between its own powers. -/
def PositiveBands (b : ℕ → ℕ) : Prop :=
  ∀ p q t : ℕ, q≤p → p<t → t≤2*q →
    ∃ c L : ℕ, 0<c ∧ ∀ H≥L, H≤c*(IntrinsicBand.labels b p q t H).card

/-- The remaining case, with all quantities expressed over the naturals. -/
def Remaining : Prop :=
  ∀ b : ℕ → ℕ, Consistent b → PositiveBands b → ∀ m M U : ℕ,
    ∃ N ≥ U, m*value b N<N ∨ M*N<value b N

/-- Exact equivalence with the unreduced signed H2 declaration above, copied
byte for byte from the parent reduction. The Remaining hypothesis stays open. -/
theorem equivalent :
    OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3_H1_R1.H2 ↔ Remaining := by
  constructor
  · exact fun all b consistent _ => all b consistent
  · intro remaining b consistent m M U
    by_contra failed
    have lower (n : ℕ) (hn : U≤n) : 4^n≤m*value b (4^n) := by
      have horizon (j : ℕ) : j≤4^j := by
        induction j with
        | zero => decide
        | succ j ih =>
          have pos : 0<(4:ℕ)^j := Nat.pow_pos (by decide)
          rw [pow_succ]; omega
      exact Nat.le_of_not_gt (fun bad => failed ⟨4^n,hn.trans (horizon n),Or.inl bad⟩)
    have bands : PositiveBands b := fun p q t qp pt tq =>
      IntrinsicBand.positive_density b consistent p q t qp pt tq m U lower
    exact failed (remaining b consistent bands m M U)

end Erdos1191.CriticalReduction
#print axioms Erdos1191.CriticalReduction.equivalent
