import FourMissingGrid
import Mathlib

namespace Erdos132.FourMissingGrid

theorem bounded (m : ℕ) (cap : ∀k : ℕ,2≤k→Nat.Coprime k m→m≤6*k+4) : m≤70 := by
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
  · have bound:=cap 7 (by decide) (seven.coprime_iff_not_dvd.mpr div)
    omega

theorem table : ∀m : Fin 71, m.val<13 ∨ m.val∈orders ∨
    ∃k : Fin 8,2≤k.val ∧ Nat.Coprime k.val m.val ∧ 6*k.val+4<m.val := by decide +kernel

theorem finite_orders (m : ℕ) (large : 13≤m)
    (cap : ∀k : ℕ,2≤k→Nat.Coprime k m→m≤6*k+4) : m∈orders := by
  have top:=bounded m cap
  rcases table ⟨m,by omega⟩ with small|good|bad
  · omega
  · exact good
  · obtain ⟨k,lo,cp,cut⟩:=bad
    exact False.elim ((not_lt_of_ge (cap k lo cp)) cut)

theorem checked_all {m : ℕ} (hm : m∈orders) : atOrder m=true := by
  simp only [orders,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checked13
  · exact checked14
  · exact checked15
  · exact checked16
  · exact checked18
  · exact checked20
  · exact checked22
  · exact checked24
  · exact checked30

theorem strict {m : ℕ} (hm : m∈orders) {a b c : ℕ} (ha : 0<a) (hab : a<b)
    (hbc : b<c) (hc : c<m) : bound m a b c<m := by
  have all:=checked_all hm
  have atA:=List.all_eq_true.mp all a (List.mem_range.mpr (by omega))
  have atB:=List.all_eq_true.mp atA b (List.mem_range.mpr (by omega))
  have atC:=List.all_eq_true.mp atB c (List.mem_range.mpr hc)
  simpa [ha,hab,hbc] using atC

end Erdos132.FourMissingGrid
#print axioms Erdos132.FourMissingGrid.bounded
#print axioms Erdos132.FourMissingGrid.finite_orders
#print axioms Erdos132.FourMissingGrid.strict
