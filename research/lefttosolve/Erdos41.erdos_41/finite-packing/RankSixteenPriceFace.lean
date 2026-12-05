module
prelude
public import Init

@[expose] public section
namespace Erdos41.RankSixteenPriceFace

/-- The only possible equality with 13/20 among the first sixteen
one-based cubic denominators is the tenth term, whose value is 650. -/
theorem equality (i a : Nat) (pos : 1≤i) (cap : i≤16) (eq : 20*a=13*i^3) :
    i=10 ∧ a=650 := by
  have table : ∀j : Fin 17,1≤j.val → (13*j.val^3)%20=0 → j.val=10 := by decide +kernel
  have zero : (13*i^3)%20=0 := by rw [←eq]; omega
  have atTen : i=10 := table ⟨i,by omega⟩ pos zero
  subst i
  change 20*a=13000 at eq
  omega

/-- The least representable rational price above 13/20 through rank 16
is 2194/3375 and occurs at rank 15. -/
theorem next (i a : Nat) (pos : 1≤i) (cap : i≤16) (over : 13*i^3<20*a) :
    2194*i^3≤3375*a := by
  have table : ∀j : Fin 17,1≤j.val → 2194*j.val^3≤3375*(13*j.val^3/20+1) := by decide +kernel
  have step : 13*i^3/20+1≤a := by omega
  exact Nat.le_trans (table ⟨i,by omega⟩ pos) (Nat.mul_le_mul_left 3375 step)

theorem attained_at_fifteen : 13*15^3<20*2194 ∧ 2194*15^3=3375*2194 := by decide +kernel

/-- Hence the previous strict lower bound and an exhaustive check of
the single anchored face cover every normalized row. The arithmetic
reduction does not require an additive hypothesis. -/
theorem dichotomy (a : Nat → Nat) (lower : ∃i,1≤i ∧ i≤16 ∧ 13*i^3≤20*a i) :
    ((∀j,1≤j → j≤16 → 20*a j≤13*j^3) ∧ a 10=650) ∨
      ∃j,1≤j ∧ j≤16 ∧ 2194*j^3≤3375*a j := by
  by_cases hit : ∃j,1≤j ∧ j≤16 ∧ 13*j^3<20*a j
  · obtain ⟨j,hj,up,over⟩:=hit
    exact Or.inr ⟨j,hj,up,next j (a j) hj up over⟩
  · have all (j : Nat) (lo : 1≤j) (hi : j≤16) : 20*a j≤13*j^3 := by
      exact Nat.le_of_not_gt (fun h=>hit ⟨j,lo,hi,h⟩)
    obtain ⟨i,pos,cap,old⟩:=lower
    have eq:=equality i (a i) pos cap (Nat.le_antisymm (all i pos cap) old)
    exact Or.inl ⟨all,eq.1 ▸ eq.2⟩

end Erdos41.RankSixteenPriceFace
#print axioms Erdos41.RankSixteenPriceFace.equality
#print axioms Erdos41.RankSixteenPriceFace.next
#print axioms Erdos41.RankSixteenPriceFace.dichotomy
