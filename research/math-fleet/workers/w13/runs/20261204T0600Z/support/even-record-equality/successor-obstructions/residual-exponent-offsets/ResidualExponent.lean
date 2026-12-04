module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Tactic

/-! Uncompiled support draft: strip residual factors outside the base,
retain genuine neighbor divisor bounds, and transfer them to both scores.
No primitive divisor existence axiom is asserted. -/

@[expose] public section
namespace W13ResidualExponent

theorem stripped_neighbor_lower {A A0 B d Lm Lp : ℕ}
    (hA : 0 < A) (hpow : 1 < B^d) (hdvd : A0 ∣ A)
    (hm : Lm ≤ (A0*(B^d-1)).divisors.card)
    (hp : Lp ≤ (A0*(B^d+1)).divisors.card) :
    Lm ≤ (A*B^d-A).divisors.card ∧
    Lp ≤ (A*B^d+A).divisors.card := by
  have hneg : A*B^d-A = A*(B^d-1) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have hpos : A*B^d+A = A*(B^d+1) := by
    rw [Nat.mul_add, Nat.mul_one]
  rw [hneg, hpos]
  have hmn : A*(B^d-1) ≠ 0 := Nat.mul_ne_zero hA.ne' (by omega)
  have hpn : A*(B^d+1) ≠ 0 := Nat.mul_ne_zero hA.ne' (by omega)
  exact ⟨hm.trans (Finset.card_le_card
    (Nat.divisors_subset_of_dvd hmn (hdvd.mul_right (B^d-1)))),
    hp.trans (Finset.card_le_card
    (Nat.divisors_subset_of_dvd hpn (hdvd.mul_right (B^d+1))))⟩

/-- The excluded residual factors need not be coprime to the neighbors. -/
theorem residual_offset_two_sided {A A0 B d n T Lm Lp : ℕ}
    (hA : 0 < A) (hpow : 1 < B^d) (hdvd : A0 ∣ A)
    (hT : (A*B^d).divisors.card = T)
    (heq : A*B^d+T = n+2)
    (hroom : A+2 < T)
    (hm : Lm ≤ (A0*(B^d-1)).divisors.card)
    (hp : Lp ≤ (A0*(B^d+1)).divisors.card)
    (hminus : T+A < Lm) (hplus : T < Lp+A) :
    A*B^d-A < n ∧ A*B^d+A < n ∧
    n+2 < (A*B^d-A)+(A*B^d-A).divisors.card ∧
    n+2 < (A*B^d+A)+(A*B^d+A).divisors.card := by
  have hmul : A ≤ A*B^d := by
    simpa using Nat.mul_le_mul_left A (show 1 ≤ B^d by omega)
  have h := stripped_neighbor_lower hA hpow hdvd hm hp
  omega

theorem explicit_residue_seed :
    (16*67567+8 : ℕ) % 360360 = 0 ∧
    (16*67567+8 : ℕ) % 64 = 56 ∧
    (16*67567+8 : ℕ) % 17 = 16 := by decide

theorem explicit_score_margin :
    (5*(19253807052480+2)*(2*19253807052480+1)+16*67567 : ℕ)
       < 2^92 := by decide

#print axioms stripped_neighbor_lower
#print axioms residual_offset_two_sided
#print axioms explicit_residue_seed
#print axioms explicit_score_margin

end W13ResidualExponent
