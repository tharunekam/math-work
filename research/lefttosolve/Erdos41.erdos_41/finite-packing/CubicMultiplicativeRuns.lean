module
prelude
public import Init.Data.Nat.Lemmas
public import Init.Omega

@[expose] public section
namespace Erdos41.CubicMultiplicativeRuns

/-- A single sufficiently high price pays every deadline through a prescribed multiple of its rank. -/
theorem from_peak (a : Nat → Nat) (up : ∀i j,i≤j → a i≤a j)
    (i m c : Nat) (peak : (c*m^3)*i^3<a i) :
    ∀j, i≤j → j≤m*i → c*j^3<a j := by
  intro j ij ji
  have bound := Nat.mul_le_mul_left c (Nat.pow_le_pow_left ji 3)
  rw [Nat.mul_pow,←Nat.mul_assoc] at bound
  exact Nat.lt_of_le_of_lt bound (Nat.lt_of_lt_of_le peak (up i j ij))

/-- Arbitrarily high cubic prices are equivalent to arbitrarily late multiplicative
intervals, of any required length, on which every price exceeds any required threshold. -/
theorem iff_runs (a : Nat → Nat) (up : ∀i j,i≤j → a i≤a j) :
    (∀c N : Nat,∃i,N<i ∧ c*i^3<a i) ↔
    ∀c m N : Nat,∃i,N<i ∧ ∀j,i≤j → j≤(m+1)*i → c*j^3<a j := by
  constructor
  · intro peaks c m N
    cases peaks (c*(m+1)^3) N with
    | intro i hi => exact ⟨i,hi.1,from_peak a up i (m+1) c hi.2⟩
  · intro runs c N
    cases runs c 0 N with
    | intro i hi => exact ⟨i,hi.1,hi.2 i (Nat.le_refl _) (by simp)⟩

end Erdos41.CubicMultiplicativeRuns
#print axioms Erdos41.CubicMultiplicativeRuns.from_peak
#print axioms Erdos41.CubicMultiplicativeRuns.iff_runs
