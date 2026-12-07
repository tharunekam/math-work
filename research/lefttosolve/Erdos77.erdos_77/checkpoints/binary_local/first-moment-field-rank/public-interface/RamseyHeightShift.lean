module
prelude
public import RamseyCostCauchy
public import Init.Omega

public section

namespace Erdos77RankCost

theorem height_succ_window (n : Nat) : height n≤height (n+1) ∧
    height (n+1)≤height n+1 := by
  have cover (a : Nat) : a≤2^height a := (height_le_iff _ _).mp (Nat.le_refl _)
  refine ⟨(height_le_iff _ _).mpr (Nat.le_trans (Nat.le_succ _) (cover _)),
    (height_le_iff _ _).mpr ?_⟩
  have hn := cover n
  have pos : 0<2^height n := Nat.pow_pos (by decide : 0<2)
  rw [Nat.pow_succ]
  omega

theorem ratio_cauchy_congr {u v : Nat→Nat} (start : Nat) (eq : ∀ n,start≤n → u n=v n) :
    RatioCauchy u ↔ RatioCauchy v := by
  have change {a b : Nat→Nat} (same : ∀ n,start≤n → a n=b n) (c : RatioCauchy a) :
      RatioCauchy b := by
    intro p
    obtain ⟨l,h⟩ := c p
    refine ⟨start+l,?_⟩
    intro m n hm hn
    rw [←same m (by omega),←same n (by omega)]
    exact h m n (by omega) (by omega)
  exact ⟨change eq,change (fun n h => (eq n h).symm)⟩

/-- Passing from critical order R−1 to the Ramsey threshold R preserves
the exact Cauchy test on normalized dyadic heights. -/
theorem height_succ_cauchy (u : Nat→Nat) :
    RatioCauchy (fun n => height (u n)) ↔ RatioCauchy (fun n => height (u n+1)) := by
  let w (n : Nat) := if n≤1 then height (u n+1) else height (u n)
  have near : RatioCauchy (fun n => height (u n)) ↔ RatioCauchy w :=
    ratio_cauchy_congr 2 (fun n h => by simp only [w,if_neg (show ¬n≤1 by omega)])
  apply Iff.trans near
  apply cost_cauchy_iff
  intro n hn
  by_cases low : n≤1
  · simp only [w,if_pos low]
    exact ⟨Nat.le_refl _,Nat.le_add_right _ _⟩
  · simp only [w,if_neg low]
    have pos : 1≤height n := by
      by_cases h : height n=0
      · have small := (height_le_iff n 0).mp (Nat.le_of_eq h)
        change n≤1 at small
        omega
      · omega
    have span:=height_succ_window (u n)
    exact ⟨span.1,Nat.le_trans span.2 (Nat.add_le_add_left pos _)⟩

end Erdos77RankCost

#print axioms Erdos77RankCost.height_succ_window
#print axioms Erdos77RankCost.height_succ_cauchy
