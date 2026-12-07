module
prelude
public import Init

@[expose] public section
namespace Erdos41.CubicCliqueCount

theorem bracket (m : Nat) (hp : 0<m) : ∃j,m≤8^j ∧ (j=0 ∨ 8^(j-1)<m) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : m=0
    · subst m
      exact ⟨0,by decide,Or.inl rfl⟩
    · obtain ⟨j,prior,below⟩ := ih (by omega)
      by_cases same : m+1≤8^j
      · refine ⟨j,same,?_⟩
        rcases below with eq|low
        · exact Or.inl eq
        · exact Or.inr (by omega)
      · refine ⟨j+1,?_,Or.inr ?_⟩
        · rw [Nat.pow_succ]
          have positive : 0<(8:Nat)^j := Nat.pow_pos (by decide)
          omega
        · simpa only [Nat.add_sub_cancel] using (show 8^j<m+1 by omega)

theorem stage_for (m : Nat) (hp : 0<m) :
    ∃j,m≤8^j ∧ 3375^(j+1)≤3375^2*m^4 := by
  obtain ⟨j,lo,bracketed⟩ := bracket m hp
  refine ⟨j,lo,?_⟩
  cases j with
  | zero =>
    have mOne : m=1 := by
      change m≤1 at lo
      omega
    subst m
    decide
  | succ k =>
    have low : 8^k<m := by simpa using bracketed
    have bridge : (3375:Nat)^k≤(8^k)^4 := by
      calc (3375:Nat)^k ≤ (8^4)^k := Nat.pow_le_pow_left (by decide) k
           _ = (8^k)^4 := by rw [←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm 4 k]
    have small := Nat.le_trans bridge (Nat.pow_le_pow_left (Nat.le_of_lt low) 4)
    have exponent : k+1+1=2+k := by omega
    rw [exponent,Nat.pow_add]
    exact Nat.mul_le_mul_left _ small

end Erdos41.CubicCliqueCount
#print axioms Erdos41.CubicCliqueCount.bracket
#print axioms Erdos41.CubicCliqueCount.stage_for
