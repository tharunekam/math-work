import OMAStatements.S_oeis_a087597
import TerminalDigits

namespace A087597.W125.TerminalDigits

open OMA.S_oeis_a087597

/-- The numeral recursion used in the repdigit classification is exactly A040115. -/
theorem difference_registered (n : ℕ) : difference n=a040115 n := by
  by_cases hn : n<10
  · rw [difference.eq_def,dif_pos hn]
    interval_cases n <;> decide
  · rw [difference.eq_def,dif_neg hn,difference_registered (n/10)]
    let x := n/10
    let a := n%10
    have hx : 0<x := by dsimp [x]; omega
    have ha : a<10 := Nat.mod_lt _ (by decide)
    have digit : a040115 (a+10*x)=Int.natAbs ((a:ℤ)-↑(x%10))+10*a040115 x := by
      unfold a040115
      rw [Nat.digits_add 10 (by decide) a x ha (Or.inr (by omega))]
      rw [Nat.digits_of_two_le_of_pos (n:=x) (by decide : 2≤10) hx]
      rfl
    have hn' : a+10*x=n := by dsimp [a,x]; omega
    rw [hn'] at digit
    rw [digit]
    change gap a (x%10)+10*a040115 x=Int.natAbs ((a:ℤ)-↑(x%10))+10*a040115 x
    unfold gap
    omega
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

/-- Catalogue membership along any triangular index equals the elementary output test. -/
theorem registered_tri_iff (i : ℕ) :
    tri i ∈ a087597Set ↔ ∃ j, difference (tri i)=tri j := by
  change ((∃ k,tri i=tri k) ∧ ∃ j,a040115 (tri i)=tri j) ↔ _
  constructor
  · rintro ⟨_,j,hj⟩
    exact ⟨j,(difference_registered _).trans hj⟩
  · rintro ⟨j,hj⟩
    exact ⟨⟨i,rfl⟩,j,(difference_registered _).symm.trans hj⟩

theorem registered_four_complete (d k : ℕ) (hd : d=2 ∨ d=4 ∨ d=5 ∨ d=7) (hk : 0<k) :
    tri (rep d k) ∈ a087597Set ↔ k=1 ∧ d≠5 :=
  (registered_tri_iff _).trans (four_complete d k hd hk)

#print axioms difference_registered
#print axioms registered_tri_iff
#print axioms registered_four_complete
end A087597.W125.TerminalDigits
