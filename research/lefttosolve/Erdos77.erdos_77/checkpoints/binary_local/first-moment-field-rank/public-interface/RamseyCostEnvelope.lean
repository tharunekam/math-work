module
prelude
public import RamseyCriticalEditDeficit
public import Init.ByCases
public import Init.RCases
public import Init.Omega

@[expose] public section

namespace Erdos77RankCost

open Erdos77FactorRigidity Erdos77Universality Erdos77GreedyIndependence

/-- An additive dyadic budget for the rank and normalized unordered-pair errors.
The allowance q=s+r can be split differently at every order. -/
def Feasible (K : Type) [Lean.Grind.Field K] {V : Type}
    (R : V → V → Bool) (S : List V) (q : Nat) : Prop :=
  ∃ r s : Nat, ∃ M : V → V → K,
    r+s≤q ∧ FactorRankAtMost r M ∧ 2*errorCount R M S+S.length≤S.length*2^s

private theorem total_pairs (E : V → V → Bool) (S : List V) :
    2*edges E S+S.length≤S.length*S.length := by
  induction S with
  | nil => exact Nat.le_refl 0
  | cons x S ih =>
    have degree_le : degree E S x≤S.length := List.length_filter_le (E x) S
    change 2*(degree E S x+edges E S)+(S.length+1)≤(S.length+1)*(S.length+1)
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
    omega

/-- A zero-rank approximation always certifies any dyadic scale covering the
vertex count.  No assumption on the coloring or the field is needed. -/
theorem feasible_of_order_le (K : Type) [Lean.Grind.Field K] {V : Type}
    (R : V → V → Bool) (S : List V) (q : Nat) (scale : S.length≤2^q) :
    Feasible K R S q := by
  let M : V → V → K := fun _ _ => 0
  refine ⟨0,q,M,by omega,⟨fun _ => (),fun _ => (),fun _ _ => rfl⟩,?_⟩
  exact Nat.le_trans (total_pairs (marked R M) S) (Nat.mul_le_mul_left S.length scale)

/-- Any feasible rank--error split for a coloring with no monochromatic k-set
has 2^q greater than N/k. This holds for every field and every split. -/
theorem order_lt_of_feasible {K V : Type} [Lean.Grind.Field K]
    (R : V → V → Bool) (sym : ∀ x y,R x y=R y x) (S : List V)
    (k q : Nat) (pos : 0<k) (avoid : ∀ c T,Mono R c S T → T.length<k)
    (budget : Feasible K R S q) : S.length<k*2^q := by
  obtain ⟨r,s,M,within,rank,errors⟩ := budget
  by_cases small : S.length<k*2^q
  · exact small
  · have deficit := Erdos77CriticalFieldRank.avoiding_field_errors R sym M S k q r s
      pos (by omega) within avoid rank
    omega

end Erdos77RankCost

#print axioms Erdos77RankCost.feasible_of_order_le
#print axioms Erdos77RankCost.order_lt_of_feasible
