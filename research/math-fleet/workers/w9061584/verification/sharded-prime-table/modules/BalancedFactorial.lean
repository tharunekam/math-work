import Mathlib.Data.Nat.Factorial.Basic

namespace W84Factorial

private theorem append (lo a b : Nat) :
    lo.ascFactorial a * (lo + a).ascFactorial b = lo.ascFactorial (a + b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    calc
      lo.ascFactorial a * (lo + a).ascFactorial (b + 1) =
          (lo + a + b) * (lo.ascFactorial a * (lo + a).ascFactorial b) := by
            rw [Nat.ascFactorial_succ]
            ac_rfl
      _ = lo.ascFactorial (a + (b + 1)) := by
            rw [ih, Nat.add_succ, Nat.ascFactorial_succ, Nat.add_assoc]

def interval : Nat → Nat → Nat → Nat
  | 0, lo, count => lo.ascFactorial count
  | depth + 1, lo, count =>
      let m := count / 2
      interval depth lo m * interval depth (lo + m) (count - m)

theorem interval_eq (depth lo count : Nat) :
    interval depth lo count = lo.ascFactorial count := by
  induction depth generalizing lo count with
  | zero => rfl
  | succ depth ih =>
    simp only [interval, ih, append]
    exact congrArg (Nat.ascFactorial lo) (by omega)

theorem full : interval 9 1 7001 = Nat.factorial 7001 := by
  rw [interval_eq, Nat.one_ascFactorial]

end W84Factorial
