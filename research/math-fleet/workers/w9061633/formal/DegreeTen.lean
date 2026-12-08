import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic

namespace E19Degree
open Finset
abbrev Point := Fin 13
abbrev Block := Finset Point
def degree (L : Finset Block) (v : Point) := (L.filter (fun b => v∈b)).card

theorem incidences (L : Finset Block) : ∑ v : Point, degree L v = ∑ b∈L,b.card := by
  classical
  calc
    ∑ v : Point, degree L v = ∑ v : Point, ∑ b∈L,if v∈b then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      rw [←Finset.sum_filter]
      simp [degree]
    _ = ∑ b∈L,∑ v : Point,if v∈b then 1 else 0 := Finset.sum_comm
    _ = ∑ b∈L,b.card := by
      apply Finset.sum_congr rfl
      intro b _
      rw [←Finset.sum_filter]
      simp

/-- For blocks of sizes two through five, choose(s,2)+5≤3s.
Summation over 55 or more lines covering the 78 unordered pairs gives
at least 118 point-line incidences. -/
theorem point_of_degree_ten (L : Finset Block)
    (count : 55≤L.card) (sizes : ∀ b∈L,2≤b.card ∧ b.card≤5)
    (pairTotal : ∑ b∈L,b.card.choose 2=78) : ∃ v : Point,10≤degree L v := by
  classical
  have small {n : Nat} (lo : 2≤n) (hi : n≤5) : n.choose 2+5≤3*n := by
    have choices : n=2 ∨ n=3 ∨ n=4 ∨ n=5 := by omega
    rcases choices with eq|eq|eq|eq <;> rw [eq] <;> decide
  have sumBound : (∑ b∈L,b.card.choose 2)+L.card*5 ≤ 3*(∑ b∈L,b.card) := by
    calc
      (∑ b∈L,b.card.choose 2)+L.card*5 = ∑ b∈L,(b.card.choose 2+5) := by
        simp [Finset.sum_add_distrib]
      _ ≤ ∑ b∈L,3*b.card := Finset.sum_le_sum (fun b hb => small (sizes b hb).1 (sizes b hb).2)
      _ = 3*(∑ b∈L,b.card) := (Finset.mul_sum _ _ _).symm
  by_contra h
  have cap (v : Point) : degree L v≤9 := by
    by_contra ne
    exact h ⟨v,by omega⟩
  have le := Finset.sum_le_sum (s:=Finset.univ) (fun v _ => cap v)
  rw [incidences] at le
  have exactNine : (∑ _v : Point,(9:Nat))=117 := by decide
  rw [exactNine] at le
  omega

end E19Degree
#print axioms E19Degree.point_of_degree_ten
