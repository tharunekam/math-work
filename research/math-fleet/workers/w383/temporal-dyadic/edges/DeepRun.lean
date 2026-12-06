prelude
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Div.Basic

namespace Rule30DeepRun

def next (row : Nat) : Nat := (row <<< 2) ^^^ ((row <<< 1) ||| row)

def run (width seed : Nat) : Nat → Nat
  | 0 => seed
  | t+1 => next (run width seed t) % 2^width

theorem run_add (w a n m : Nat) : run w a (n+m)=run w (run w a n) m := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (fun x => next x % 2^w) ih

end Rule30DeepRun
#print axioms Rule30DeepRun.run_add
