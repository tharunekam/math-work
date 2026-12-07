import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic

namespace Erdos132.TwoCosetOrder

def orders : List ℕ := [4,5,6,7,8,9,10,11,12,14,16,18,24,30]

/-- The union of the two spoke comparisons gives m≤6k for every allowed
cyclotomic multiplier. Taking 7 or a neighbor of m/7 yields an absolute
bound without a separate general torsion-point estimate. -/
theorem bounded (m : ℕ) (cap : ∀k : ℕ,2≤k→Nat.Coprime k m→m≤6*k) : m≤42 := by
  have seven : Nat.Prime 7 := by norm_num
  have consecutive (t : ℕ) : Nat.Coprime t (t+1) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_one_right t)
  by_cases div : 7∣m
  · obtain ⟨t,rfl⟩:=div
    by_contra! huge
    by_cases pos : 7∣t+1
    · have neg : ¬7∣t-1 := by omega
      have a : Nat.Coprime (t-1) 7 := (seven.coprime_iff_not_dvd.mpr neg).symm
      have b : Nat.Coprime (t-1) t := by
        simpa only [Nat.sub_add_cancel (by omega : 1≤t)] using consecutive (t-1)
      have estimate:=cap (t-1) (by omega) (a.mul_right b)
      omega
    · have a : Nat.Coprime (t+1) 7 := (seven.coprime_iff_not_dvd.mpr pos).symm
      have estimate:=cap (t+1) (by omega) (a.mul_right (consecutive t).symm)
      omega
  · exact cap 7 (by decide) (seven.coprime_iff_not_dvd.mpr div)

theorem table : ∀m : Fin 43, m.val<4 ∨ m.val∈orders ∨
    ∃k : Fin 8,2≤k.val ∧ Nat.Coprime k.val m.val ∧ 6*k.val<m.val := by decide +kernel

theorem finite_orders (m : ℕ) (large : 4≤m)
    (cap : ∀k : ℕ,2≤k→Nat.Coprime k m→m≤6*k) : m∈orders := by
  have top:=bounded m cap
  rcases table ⟨m,by omega⟩ with small|good|bad
  · omega
  · exact good
  · obtain ⟨k,lo,cp,cut⟩:=bad
    exact False.elim ((not_lt_of_ge (cap k lo cp)) cut)

end Erdos132.TwoCosetOrder
#print axioms Erdos132.TwoCosetOrder.bounded
#print axioms Erdos132.TwoCosetOrder.table
#print axioms Erdos132.TwoCosetOrder.finite_orders
