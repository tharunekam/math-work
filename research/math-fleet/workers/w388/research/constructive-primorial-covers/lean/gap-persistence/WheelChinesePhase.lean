module

public import Mathlib.Data.Nat.ModEq

namespace W388GapPersistence

/-- The first product period contains a copy in which the prescribed old
    unit is removed by the added coprime modulus. -/
public theorem choose_middle_copy {m q b : Nat} (mpos : 0 < m) (qpos : 0 < q)
    (old : b < m) (cop : m.Coprime q) :
    ∃ i, i < q ∧ q ∣ b+i*m := by
  let z := Nat.chineseRemainder cop b 0
  have bound : (z : Nat) < m*q := Nat.chineseRemainder_lt_mul cop b 0 mpos.ne' qpos.ne'
  have congr : (z : Nat)%m=b := by
    calc
      (z : Nat)%m = b%m := z.2.1
      _ = b := Nat.mod_eq_of_lt old
  have eq : b+((z : Nat)/m)*m=(z : Nat) := by
    rw [Nat.mul_comm ((z : Nat)/m) m]
    simpa only [congr] using Nat.mod_add_div (z : Nat) m
  refine ⟨(z : Nat)/m, (Nat.div_lt_iff_lt_mul mpos).2 (by simpa only [Nat.mul_comm] using bound),?_⟩
  rw [eq]
  exact Nat.modEq_zero_iff_dvd.mp z.2.2


#print axioms choose_middle_copy

end W388GapPersistence
