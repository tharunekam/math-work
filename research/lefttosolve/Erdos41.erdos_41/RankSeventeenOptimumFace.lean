module
prelude
public import Init
import Init.ByCases

@[expose] public section
namespace Erdos41.RankSeventeenOptimumFace

/-- Equality at the optimal rank-16 price fixes the twelfth site in every
row of length at most seventeen. -/
theorem equality (i a : Nat) (pos : 1≤i) (cap : i≤17) (eq : 576*a=395*i^3) :
    i=12 ∧ a=1185 := by
  have table : ∀j : Fin 18,1≤j.val → (395*j.val^3)%576=0 → j.val=12 := by decide +kernel
  have zero : (395*i^3)%576=0 := by rw [←eq]; omega
  have atTwelve : i=12 := table ⟨i,by omega⟩ pos zero
  subst i
  change 576*a=682560 at eq
  omega

theorem next (i a : Nat) (pos : 1≤i) (cap : i≤17) (over : 395*i^3<576*a) :
    2809*i^3≤4096*a := by
  have table : ∀j : Fin 18,1≤j.val →
      2809*j.val^3≤4096*(395*j.val^3/576+1) := by decide +kernel
  have step : 395*i^3/576+1≤a := by omega
  exact Nat.le_trans (table ⟨i,by omega⟩ pos) (Nat.mul_le_mul_left 4096 step)

theorem attained_at_sixteen : 395*16^3<576*2809 ∧ 2809*16^3=4096*2809 := by decide +kernel

theorem dichotomy (a : Nat → Nat) (lower : ∃i,1≤i ∧ i≤17 ∧ 395*i^3≤576*a i) :
    ((∀j,1≤j → j≤17 → 576*a j≤395*j^3) ∧ a 12=1185) ∨
      ∃j,1≤j ∧ j≤17 ∧ 2809*j^3≤4096*a j := by
  by_cases hit : ∃j,1≤j ∧ j≤17 ∧ 395*j^3<576*a j
  · obtain ⟨j,hj,up,over⟩ := hit
    exact Or.inr ⟨j,hj,up,next j (a j) hj up over⟩
  · have all (j : Nat) (lo : 1≤j) (hi : j≤17) : 576*a j≤395*j^3 :=
      Nat.le_of_not_gt (fun h => hit ⟨j,lo,hi,h⟩)
    obtain ⟨i,pos,cap,old⟩ := lower
    have eq := equality i (a i) pos cap (Nat.le_antisymm (all i pos cap) old)
    exact Or.inl ⟨all,eq.1 ▸ eq.2⟩

end Erdos41.RankSeventeenOptimumFace
#print axioms Erdos41.RankSeventeenOptimumFace.equality
#print axioms Erdos41.RankSeventeenOptimumFace.next
#print axioms Erdos41.RankSeventeenOptimumFace.dichotomy
