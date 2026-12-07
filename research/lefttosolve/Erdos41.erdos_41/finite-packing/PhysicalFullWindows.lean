module
prelude
public import Init.Data.Nat.Lemmas
public import Init.RCases

@[expose] public section
namespace Erdos41.PhysicalFullWindows

/-- Arbitrarily small normalized physical counts at arbitrarily late times,
expressed solely with integer prices. -/
def CofinalSmall (count : Nat → Nat) : Prop :=
  ∀p, 0<p → ∀n, ∃N, n≤N ∧ p*(count N)^3<N

/-- In the final multiplicative fraction of the physical interval [1,N],
every time simultaneously satisfies the chosen integer price. -/
def FinalWindows (count : Nat → Nat) : Prop :=
  ∀p r, 0<p → 0<r → ∀n, ∃N, n≤N ∧
    ∀T, T≤N → N≤r*T → p*(count T)^3<T

theorem equivalence (count : Nat → Nat) (mono : ∀i j, i≤j → count i≤count j) :
    CofinalSmall count ↔ FinalWindows count := by
  constructor
  · intro all p r pp rp n
    obtain ⟨N, late, small⟩ := all (r*p) (Nat.mul_pos rp pp) n
    refine ⟨N, late, ?_⟩
    intro T before proportion
    have comp := Nat.mul_le_mul_left (r*p) (Nat.pow_le_pow_left (mono T N before) 3)
    have gap : r*(p*(count T)^3) < r*T := by
      rw [← Nat.mul_assoc]
      exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt comp small) proportion
    apply Nat.lt_of_not_ge
    intro reversed
    exact (Nat.not_lt_of_ge (Nat.mul_le_mul_left r reversed)) gap
  · intro windows p pp n
    obtain ⟨N, late, run⟩ := windows p 1 pp (by decide) n
    exact ⟨N, late, run N (Nat.le_refl _) (by simp)⟩

/-- One common late endpoint works simultaneously for all weaker
prices and all smaller multiplicative fractions. -/
theorem diagonal (count : Nat → Nat) (windows : FinalWindows count) (k n : Nat)
    (positive : 0<k) : ∃N, n≤N ∧ ∀p r T, p≤k → r≤k → T≤N → N≤r*T →
      p*(count T)^3<T := by
  obtain ⟨N, late, run⟩ := windows k k positive positive n
  refine ⟨N, late, ?_⟩
  intro p r T price part before after
  have band : N≤k*T := Nat.le_trans after (Nat.mul_le_mul_right _ part)
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ price) (run T before band)

end Erdos41.PhysicalFullWindows
#print axioms Erdos41.PhysicalFullWindows.equivalence
#print axioms Erdos41.PhysicalFullWindows.diagonal
