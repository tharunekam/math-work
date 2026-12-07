import Mathlib

namespace Erdos132.TwoMissingOrders

def orders : List ℕ := [7,8,9,10,11,12,13,14,16,18,20,24,30]

theorem bounded (m : ℕ) (cap : ∀k : ℕ,2≤k→Nat.Coprime k m→m≤6*k+2) : m≤56 := by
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

theorem table : ∀m : Fin 57, m.val<7 ∨ m.val∈orders ∨
    ∃k : Fin 8,2≤k.val ∧ Nat.Coprime k.val m.val ∧ 6*k.val+2<m.val := by decide +kernel

theorem finite_orders (m : ℕ) (large : 7≤m)
    (cap : ∀k : ℕ,2≤k→Nat.Coprime k m→m≤6*k+2) : m∈orders := by
  have top:=bounded m cap
  rcases table ⟨m,by omega⟩ with small|good|bad
  · omega
  · exact good
  · obtain ⟨k,lo,cp,cut⟩:=bad
    exact False.elim ((not_lt_of_ge (cap k lo cp)) cut)

def vulnerable : ℕ→List (List ℕ)
  | 7 => []
  | 8 => [[4,5],[6,7],[3,4],[5,6]]
  | 9 => [[6]]
  | 10 => []
  | 11 => [[4],[3]]
  | 12 => []
  | 13 => [[4],[3],[5],[6]]
  | 14 => [[4],[3],[5]]
  | 16 => [[5],[3],[4],[6]]
  | 18 => [[6],[3],[4],[5]]
  | 20 => [[4],[3],[6],[5]]
  | 24 => [[4],[3],[5],[6]]
  | 30 => [[4],[3],[5],[7]]
  | _ => []

def internalCap : ℕ→ℕ
  | 7 => 2
  | 8 => 3
  | 9 => 4
  | 10 => 3
  | 11 => 4
  | 12 => 6
  | 13 => 4
  | 14 => 6
  | 16 => 6
  | 18 => 10
  | 20 => 6
  | 24 => 10
  | 30 => 14
  | _ => 0

def atHole (m hole i step offset : ℕ) : Bool :=
  let j:=(i+step*offset)%m
  (j==0)||(j==hole)

def possibleCross (m hole i : ℕ) : Bool :=
  !(i==0 || i==hole) && (List.range m).all (fun step=>
    !(Nat.gcd step m==1) || atHole m hole i step 1 || atHole m hole i step 2 ||
      (vulnerable m).any (fun offsets=>offsets.all (atHole m hole i step)))

def bound (m hole : ℕ) : ℕ :=
  ((List.range m).filter (possibleCross m hole)).length+internalCap m+2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem census : orders.all (fun m=>(List.range m).all (fun hole=>
    hole==0 || decide (bound m hole<m)))=true := by decide +kernel

theorem strict (m : ℕ) (mem : m∈orders) (hole : ℕ) (positive : 0<hole) (small : hole<m) :
    bound m hole<m := by
  have check:=List.all_eq_true.mp (List.all_eq_true.mp census m mem) hole (List.mem_range.mpr small)
  simpa [Nat.ne_of_gt positive] using check

end Erdos132.TwoMissingOrders
#print axioms Erdos132.TwoMissingOrders.bounded
#print axioms Erdos132.TwoMissingOrders.finite_orders
#print axioms Erdos132.TwoMissingOrders.census
#print axioms Erdos132.TwoMissingOrders.strict
