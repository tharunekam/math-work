import Lean.Elab.Tactic.Omega

namespace E1052.OpenTips

/-- The simple predecessors in k are consumed exactly once. The remaining
open-tip product is u, and q is the newly available simple prime. -/
theorem one_step {q a m k u : Nat} (successor : q + 1 = 2 ^ a * m * k) :
    2 ^ a * (q * u) ≤ (2 ^ a * 2 ^ a * m) * (k * u) := by
  have hq : q ≤ 2 ^ a * m * k := by omega
  calc
    2 ^ a * (q * u) ≤ 2 ^ a * ((2 ^ a * m * k) * u) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hq)
    _ = _ := by ac_rfl

/-- A finite list of low successor choices, retaining the initial and final
unconsumed products, accumulated dyadic factor, and multiplicative bound. -/
inductive Growth : Nat → Nat → Nat → Nat → Prop
  | start (s : Nat) : Growth s 1 1 s
  | step {s d b k u a m q : Nat}
      (prior : Growth s d b (k * u))
      (successor : q + 1 = 2 ^ a * m * k) :
      Growth s (d * 2 ^ a) (b * (2 ^ a * 2 ^ a * m)) (q * u)

theorem telescope {s d b t : Nat} (h : Growth s d b t) :
    d * t ≤ b * s := by
  induction h with
  | start s => simp
  | @step s d b k u a m q prior successor ih =>
    have localBound := one_step (u := u) successor
    calc
      d * 2 ^ a * (q * u) = d * (2 ^ a * (q * u)) := by ac_rfl
      _ ≤ d * ((2 ^ a * 2 ^ a * m) * (k * u)) :=
        Nat.mul_le_mul_left _ localBound
      _ = (2 ^ a * 2 ^ a * m) * (d * (k * u)) := by ac_rfl
      _ ≤ (2 ^ a * 2 ^ a * m) * (b * s) := Nat.mul_le_mul_left _ ih
      _ = _ := by ac_rfl

theorem obstruction {s d b t required : Nat} (h : Growth s d b t)
    (large : required ≤ d * t) (small : b * s < required) : False := by
  have hbound := telescope h
  omega

end E1052.OpenTips
