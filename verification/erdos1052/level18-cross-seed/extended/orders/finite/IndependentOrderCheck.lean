prelude
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Dvd
import Init.Data.List.Lemmas
import Init.Data.List.Range
import Init.Data.Int.Pow
import Init.Tactics

/-! Divisor-pair tests for the level-18 seed table. -/
namespace L18IndependentOrders

def powSteps (m b : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | f+1, e => ((powSteps m b f (e/16))^16 * b^(e%16)) % m

def residue (q v : Nat) := powSteps q 53 8 (524288*v)
def proper (q d v : Nat) := decide (d ≤ v) || residue q v != 1

def check (row : Nat × Nat) : Bool :=
  let (d,q) := row
  decide (0 < d ∧ d < 5000 ∧ 2 < q) && (residue q d == 1) &&
    (List.range 72).all (fun s =>
      !(decide (s ∣ d)) || (proper q d s && proper q d (d/s)))

end L18IndependentOrders
