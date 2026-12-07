module
prelude
public import Init.ByCases
public import Init.Data.Nat.Mod
public import RamseyCriticalRankScale
public import RamseyFieldEditDensity
public import Init.Data.AC

@[expose] public section

namespace Erdos77CriticalFieldRank

open Erdos77FactorRigidity Erdos77Universality

/-- On a host of size at least k·2^t, losing s dimensions from the
first-moment scale forces more than N(2^s−1)/2 erroneous unordered pairs. -/
theorem edit_deficit (N k t r s e : Nat) (pos : 0<k) (order : k*2^t≤N)
    (deficit : r+s≤t) (density : N^2≤(r+(k-1)*2^r)*(2*e+N)) :
    N*2^s<2*e+N := by
  have pred : k=(k-1)+1 := by omega
  have strict : r+(k-1)*2^r<k*2^r := calc
    _ < 2^r+(k-1)*2^r := Nat.add_lt_add_right Nat.lt_two_pow_self _
    _ = ((k-1)+1)*2^r := by rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]
    _ = _ := by rw [← pred]
  have capacity : (r+(k-1)*2^r)*2^s<N := calc
    _ < (k*2^r)*2^s := Nat.mul_lt_mul_of_pos_right strict (Nat.pow_pos (by decide : 0<2))
    _ = k*2^(r+s) := by rw [Nat.pow_add,Nat.mul_assoc]
    _ ≤ k*2^t := Nat.mul_le_mul_left k (Nat.pow_le_pow_right (by decide : 0<2) deficit)
    _ ≤ N := order
  have posN : 0<N := Nat.lt_of_lt_of_le (Nat.mul_pos pos (Nat.pow_pos (by decide : 0<2))) order
  have lift : N*(N*2^s)<N*(2*e+N) := calc
    _ = N^2*2^s := by rw [Nat.pow_two,Nat.mul_assoc]
    _ ≤ ((r+(k-1)*2^r)*(2*e+N))*2^s := Nat.mul_le_mul_right _ density
    _ = ((r+(k-1)*2^r)*2^s)*(2*e+N) := by ac_rfl
    _ < _ := Nat.mul_lt_mul_of_pos_right capacity (by omega)
  exact Nat.lt_of_mul_lt_mul_left lift

theorem avoiding_field_errors {V K : Type} [Lean.Grind.Field K] (G : V→V→Bool)
    (sym : ∀ x y,G x y=G y x) (M : V→V→K) (S : List V) (k t r s : Nat)
    (pos : 0<k) (order : k*2^t≤S.length) (deficit : r+s≤t)
    (avoid : ∀ c T,Mono G c S T → T.length<k) (rank : FactorRankAtMost r M) :
    S.length*2^s<2*errorCount G M S+S.length :=
  edit_deficit S.length k t r s _ pos order deficit
    (any_field_edit_density G sym M r (k-1) rank S
      (fun c T h => Nat.le_sub_one_of_lt (avoid c T h)))

end Erdos77CriticalFieldRank

#print axioms Erdos77CriticalFieldRank.edit_deficit
#print axioms Erdos77CriticalFieldRank.avoiding_field_errors
