prelude
import Init.Tactics
import Init.Omega
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Div.Basic

namespace OMA.A093811Tail

/-- The decimal prefix of n/q fits the qth finite head interval. -/
theorem small_cofactor_prefix {L n q : Nat} (hL : 2 ≤ L) (hn : n < 10^L) (hq : 0 < q) :
    (n/q)/10^(L-2) ≤ 99/q ∧ (n/q)/10^(L-2) < 100 := by
  have hundred : 100 * (10:Nat)^(L-2) = 10^L := by
    change 10^2 * 10^(L-2) = _
    rw [← Nat.pow_add, show 2 + (L-2) = L by omega]
  let a := (n/q)/10^(L-2)
  have cmp : a*q*10^(L-2) ≤ n := calc
    _ = (a*10^(L-2))*q := Nat.mul_right_comm _ _ _
    _ ≤ (n/q)*q := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ ≤ n := Nat.div_mul_le_self _ _
  have ha : a*q < 100 := by
    apply Nat.lt_of_not_ge
    intro bad
    have opp := Nat.mul_le_mul_right (10^(L-2)) bad
    rw [hundred] at opp
    omega
  have h99 : a ≤ 99/q := (Nat.le_div_iff_mul_le hq).mpr (by omega)
  have divbound := Nat.div_le_self 99 q
  exact ⟨h99, by change a < 100; omega⟩

/-- Combine the small-index estimate with the K≥18 exponent bound. -/
theorem small_index_arithmetic {K s c : Nat} (hK : 18 ≤ K)
    (hc : c ≤ 10^7) (h : s ≤ c*9^7) : 3*s < 4*9^K := by
  calc
    _ ≤ 3*(10^7*9^7) := Nat.mul_le_mul_left _ (Nat.le_trans h (Nat.mul_le_mul_right _ hc))
    _ < 4*9^18 := by decide
    _ ≤ 4*9^K := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hK)

/-- Final integer combination after the cofactor-sum partition. -/
theorem earlier_decades_arithmetic {K L head middle rem s : Nat} (hK : 18 ≤ K)
    (hL : L ≤ K-1) (short : head ≤ 5*9^L) (mid : middle ≤ 5*9^L)
    (hrem : rem ≤ 9^(K-1)) (split : head + (middle + rem) = s) : 3*s < 4*9^K := by
  have db : 9^L ≤ 9^(K-1) := Nat.pow_le_pow_right (by decide) hL
  have fac : 9^K = 9^(K-1)*9 := by
    rw [← Nat.pow_succ, show (K-1).succ = K by omega]
  have pos : 0 < 9^(K-1) := Nat.pow_pos (by decide)
  rw [fac]
  omega

end OMA.A093811Tail

#print axioms OMA.A093811Tail.small_cofactor_prefix
#print axioms OMA.A093811Tail.small_index_arithmetic
#print axioms OMA.A093811Tail.earlier_decades_arithmetic
