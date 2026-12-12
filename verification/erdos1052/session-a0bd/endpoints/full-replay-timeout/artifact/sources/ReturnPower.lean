module
prelude
public import Init.Data.Nat.Lemmas
public import Init.Data.Nat.Power2
public import Init.Data.Int.Pow
public import Init.Omega
public import Init.ByCases

@[expose] public section

namespace ReturnPower

/-! The binary recurrence and induction below follow the arithmetic part of
`Repeated41TailPratt.powLoop` and `powLoop_correct` in the shared research
branch. The wrapper uses exactly the number of binary digits as its bit budget. -/

/-- Binary exponentiation modulo n, with structural recursion on a bit budget. -/
def loop (n a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % n
  | fuel + 1, e => if e = 0 then 1 % n else
      let r := loop n a fuel (e / 2)
      (r * r * a ^ (e % 2)) % n

theorem loop_eq (n a fuel e : Nat) (he : e < 2 ^ fuel) : loop n a fuel e = a ^ e % n := by
  induction fuel generalizing e with
  | zero =>
    have hz : e = 0 := by simpa using he
    simp [loop, hz]
  | succ f ih =>
    by_cases hz : e = 0
    · simp [loop, hz]
    · have hh : e / 2 < 2 ^ f := by rw [Nat.pow_succ] at he; omega
      rw [loop, if_neg hz, ih _ hh]
      have square : (a ^ (e / 2) % n * (a ^ (e / 2) % n)) % n =
          (a ^ (e / 2) * a ^ (e / 2)) % n := by
        rw [Nat.mod_mul_mod, Nat.mul_mod_mod]
      rw [← Nat.mod_mul_mod _ (a ^ (e % 2)) n, square, Nat.mod_mul_mod,
        ← Nat.pow_add, ← Nat.pow_add]
      rw [show e / 2 + e / 2 + e % 2 = e by omega]

def powMod (n a e : Nat) : Nat := loop n a (e.log2 + 1) e

theorem powMod_eq (n a e : Nat) : powMod n a e = a ^ e % n :=
  loop_eq n a (e.log2 + 1) e Nat.lt_log2_self

end ReturnPower
