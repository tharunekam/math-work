module
prelude
public import Repeated41ForestIntervals
import Init.Data.Nat.Mod
import Init.Data.Nat.Lemmas
import Init.Omega
import Init.RCases

public section
namespace Repeated41ForestSplit

private theorem odd41 (v : Nat) : 41^v%2 = 1 := by
  induction v with
  | zero => decide
  | succ v ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

private theorem no_even_odd (n v u : Nat) : 2^(n+1)*41^v ≠ 41^u := by
  intro h
  apply Nat.noConfusion (show (0 : Nat) = 1 from calc
    0 = 2^(n+1)*41^v%2 := by
      rw [Nat.mul_mod, (Nat.two_pow_mod_two_eq_zero.mpr (Nat.zero_lt_succ n)),Nat.zero_mul]
    _ = 41^u%2 := congrArg (·%2) h
    _ = 1 := odd41 _)

private theorem prime_pair_unique {i j v u : Nat} (h : 2^i*41^v = 2^j*41^u) :
    i=j ∧ v=u := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero =>
      simp only [Nat.pow_zero,Nat.one_mul] at h
      exact ⟨rfl,(Nat.pow_right_inj (by decide : 1<41)).mp h⟩
    | succ j =>
      simp only [Nat.pow_zero,Nat.one_mul] at h
      exact False.elim (no_even_odd _ _ _ h.symm)
  | succ i ih =>
    cases j with
    | zero =>
      simp only [Nat.pow_zero,Nat.one_mul] at h
      exact False.elim (no_even_odd _ _ _ h)
    | succ j =>
      have h' : 2^i*41^v = 2^j*41^u := Nat.mul_left_cancel (by decide : 0<2)
        (by simpa [Nat.pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h)
      obtain ⟨ij,vu⟩ := ih h'
      exact ⟨congrArg Nat.succ ij,vu⟩

/-- The two valuation identities follow from the unitary balance and the exact
forest cancellations. They need not be assumed in a combinatorial application. -/
theorem recover_widths {a e BS BT VS VT : Nat} {S T : List Nat}
    (bin : (2^a+1)*num S = 2^BS*41^VS*S.prod)
    (rep : (41^e+1)*num T = 2^(BT+1)*41^VT*T.prod)
    (positiveS : 0<S.prod) (positiveT : 0<T.prod)
    (balance : (2^a+1)*(41^e+1)*num S*num T =
        2^(a+1)*41^e*S.prod*T.prod) :
    a=BS+BT ∧ e=VS+VT := by
  have rearrange : ((2^a+1)*num S)*((41^e+1)*num T) = (2^a+1)*(41^e+1)*num S*num T := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm]
  rw [bin,rep,balance] at rearrange
  have cleared : 2^(BS+(BT+1))*41^(VS+VT) = 2^(a+1)*41^e := by
    apply Nat.mul_right_cancel (Nat.mul_pos positiveS positiveT)
    simpa [Nat.pow_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using rearrange
  obtain ⟨hB,hV⟩ := prime_pair_unique cleared
  exact ⟨(Nat.add_right_cancel (show BS+BT+1=a+1 from hB)).symm,hV.symm⟩

end Repeated41ForestSplit
