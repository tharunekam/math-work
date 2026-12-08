module
prelude
public import Init.ByCases
public import RamseyFactorRigidity
public import Init.Data.Nat.Lemmas
public import Init.Omega

@[expose] public section

namespace Erdos77CriticalFieldRank

open Erdos77FactorRigidity Erdos77Universality

/-- The spare factor k in the probabilistic Ramsey construction cancels
the homogeneous-class count; the pivot term gives strict inequality. -/
theorem first_moment_forces_width (N k t r : Nat) (hk : 0<k)
    (size : k*2^t≤N) (pivot : N≤r+(k-1)*2^r) : t<r := by
  have net : r+(k-1)*2^r<k*2^r := by
    have h : k=(k-1)+1 := by omega
    calc
      _ < 2^r+(k-1)*2^r := Nat.add_lt_add_right Nat.lt_two_pow_self _
      _ = ((k-1)+1)*2^r := by rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]
      _ = k*2^r := by rw [← h]
  by_cases good : t<r
  · exact good
  · have hi : r≤t := by omega
    have pow := Nat.pow_le_pow_right (by decide : 0<2) hi
    have bad := Nat.mul_le_mul_left k pow
    omega

/-- Any exact width-r representation of an avoiding graph on at least
k·2^t vertices has r>t, over every field and with arbitrary diagonal. -/
theorem avoiding_host_forces_width {V K : Type} [Lean.Grind.Field K]
    (G : V → V → Bool) (sym : ∀ x y,G x y=G y x) (M : V → V → K)
    (r k t : Nat) (hk : 0<k) (rank : FactorRankAtMost r M)
    (S : List V) (unique : S.Nodup) (size : k*2^t≤S.length)
    (avoid : ∀ c T,Mono G c S T → T.length<k)
    (fit : ∀ x∈S,∀ y∈S,x≠y → M x y=if G x y then 1 else 0) : t<r := by
  apply first_moment_forces_width S.length k t r hk size
  exact exact_order G sym M r (k-1) rank S unique
    (fun c T h => Nat.le_sub_one_of_lt (avoid c T h)) fit

end Erdos77CriticalFieldRank

#print axioms Erdos77CriticalFieldRank.first_moment_forces_width
#print axioms Erdos77CriticalFieldRank.avoiding_host_forces_width
