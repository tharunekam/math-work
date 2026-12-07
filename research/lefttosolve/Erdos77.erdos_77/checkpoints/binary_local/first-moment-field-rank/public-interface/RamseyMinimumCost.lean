module
prelude
public import RamseyCostEnvelope
public import Init.WF
public import Init.Omega

@[expose] public section

namespace Erdos77RankCost

open Erdos77Universality

/-- The least dyadic exponent that covers n. -/
def height (n : Nat) := if n≤1 then 0 else (n-1).log2+1

theorem height_le_iff (n m : Nat) : height n≤m ↔ n≤2^m := by
  by_cases small : n≤1
  · rw [height,if_pos small]
    have positive : 0<2^m := Nat.pow_pos (by decide : 0<2)
    omega
  · rw [height,if_neg small]
    have h : n-1≠0 := by omega
    have eq : (n-1).log2<m ↔ n-1<2^m := Nat.log2_lt h
    omega

private theorem attained_minimum {P : Nat → Prop} (n : Nat) :
    P n → ∃ m, P m ∧ ∀ j, P j → m≤j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hit
    by_cases smaller : ∃ j, j<n ∧ P j
    · obtain ⟨j,lt,pj⟩ := smaller
      exact ih j lt pj
    · refine ⟨n,hit,?_⟩
      intro j pj
      by_cases lt : j<n
      · exact False.elim (smaller ⟨j,lt,pj⟩)
      · omega

/-- Over any field the optimal rank/error exponent on a k-clique avoider
differs from the dyadic height of its order by at most the height of k. -/
theorem minimum_cost_window (K : Type) [Lean.Grind.Field K] {V : Type}
    (R : V → V → Bool) (sym : ∀ x y,R x y=R y x) (S : List V)
    (k : Nat) (pos : 0<k) (avoid : ∀ c T,Mono R c S T → T.length<k) :
    ∃ q, Feasible K R S q ∧ (∀ z,Feasible K R S z → q≤z) ∧
      q≤height S.length ∧ height S.length≤q+height k := by
  have cover (n : Nat) : n≤2^height n := (height_le_iff n _).mp (Nat.le_refl _)
  have trivial := feasible_of_order_le K R S (height S.length) (cover _)
  obtain ⟨q,feasible,least⟩ := attained_minimum (P:=Feasible K R S) _ trivial
  refine ⟨q,feasible,least,least _ trivial,(height_le_iff _ _).mpr ?_⟩
  have lo := order_lt_of_feasible R sym S k q pos avoid feasible
  calc
    _ ≤ k*2^q := Nat.le_of_lt lo
    _ ≤ 2^height k*2^q := Nat.mul_le_mul_right _ (cover k)
    _ = _ := by rw [Nat.add_comm q (height k),Nat.pow_add]

end Erdos77RankCost

#print axioms Erdos77RankCost.height_le_iff
#print axioms Erdos77RankCost.minimum_cost_window
