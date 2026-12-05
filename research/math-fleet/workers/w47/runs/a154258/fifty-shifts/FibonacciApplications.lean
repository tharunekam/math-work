module

public import FiftyBase
public import MovingBoundary
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Algebra.Group.Nat.Even

@[expose] public section
namespace A154258.FiftyCore

theorem fibPair_eq (n : Nat) : fibPair n = (Nat.fib n, Nat.fib (n+1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((fibPair n).2, (fibPair n).1 + (fibPair n).2) =
      (Nat.fib (n+1), Nat.fib (n+2))
    rw [ih, Nat.fib_add_two]

theorem actual_witness {e : Witness} {par : Nat} (accepted : good e par = true) :
    1 < e.s ∧ 1 < e.t ∧ (Odd (Nat.fib e.s) ∨ Odd (Nat.fib e.t)) ∧
    e.shift = Nat.fib e.s + Nat.fib e.t ^ 2 ∧ (1+e.shift)%2 = par := by
  simpa only [good, decide_eq_true_eq, fibPair_eq, Nat.odd_iff] using accepted

theorem actual_family {w : List Witness} {par : Nat}
    (checked : w.all (fun e => good e par) = true) {e : Witness} (mem : e ∈ w) :
    1 < e.s ∧ 1 < e.t ∧ (Odd (Nat.fib e.s) ∨ Odd (Nat.fib e.t)) ∧
    e.shift = Nat.fib e.s + Nat.fib e.t ^ 2 ∧ (1+e.shift)%2 = par :=
  actual_witness (List.all_eq_true.mp checked e mem)

end A154258.FiftyCore

namespace A154258.MovingBoundary

theorem linear_index_window {lo hi i j k : Nat} (hlo : lo ≤ Nat.fib i)
    (hhi : Nat.fib j ≤ hi) (ratio : hi < 2^k*lo) : j < i+2*k :=
  index_window Nat.fib (fun h => Nat.fib_mono h)
    (fibonacci_double Nat.fib (fun h => Nat.fib_mono h) (fun _ => Nat.fib_add_two))
    hlo hhi ratio

theorem squared_index_window {lo hi i j k : Nat} (hlo : lo ≤ Nat.fib i ^ 2)
    (hhi : Nat.fib j ^ 2 ≤ hi) (ratio : hi < 2^k*lo) : j < i+2*k :=
  index_window (fun n => Nat.fib n ^ 2) (fun h => Nat.pow_le_pow_left (Nat.fib_mono h) _)
    (squared_double Nat.fib (fibonacci_double Nat.fib (fun h => Nat.fib_mono h)
      (fun _ => Nat.fib_add_two))) hlo hhi ratio

end A154258.MovingBoundary

#print axioms A154258.FiftyCore.fibPair_eq
#print axioms A154258.FiftyCore.actual_family
#print axioms A154258.MovingBoundary.linear_index_window
#print axioms A154258.MovingBoundary.squared_index_window
