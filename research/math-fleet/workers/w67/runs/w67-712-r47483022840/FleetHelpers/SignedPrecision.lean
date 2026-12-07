prelude
import FleetHelpers.SignedSeries

namespace FleetHelpers.SignedSeries
open FleetHelpers.SignedPolynomials

/-- Conversion from the block certificate to every ordinary vertex order. -/
theorem all_orders (u : Nat → Nat) (initial : u 12 ≤ 124)
    (advance : ∀ n : Nat, 12 ≤ n → (n-2)*u (n+1) ≤ (n+1)*u n)
    (n : Nat) (hn : 12 ≤ n) :
    54*u n ≤ 5*(n*((n-1)*(n-2))) + 8*n + 10 := by
  let t := (n-12)/18
  let r := (n-12)%18
  have hr : r < 18 := by dsimp [r]; omega
  have idx : 12+18*t+r = n := by dsimp [t,r]; omega
  have pred : 11+18*t+r = n-1 := by omega
  have pred₂ : 10+18*t+r = n-2 := by omega
  have upper := ceiling u initial advance t r hr
  have eqn := cubic t r hr
  rw [idx] at upper
  rw [idx, pred, pred₂] at eqn
  omega

/-- An explicit modulus for the asymptotic signed ceiling of five ninths.
Since n(n−1)(n−2)=6 choose(n,3), this gives the normalized bound 5/9+1/(9*K) at every n≥12+9*K. -/
theorem precision (u : Nat → Nat) (initial : u 12 ≤ 124)
    (advance : ∀ n : Nat, 12 ≤ n → (n-2)*u (n+1) ≤ (n+1)*u n)
    (n K : Nat) (hn : 12+9*K ≤ n) :
    54*K*u n ≤ (5*K+1)*(n*((n-1)*(n-2))) := by
  let v := n*((n-1)*(n-2))
  have b : 54*u n ≤ 5*v + (8*n+10) := by
    have h := all_orders u initial advance n (by omega)
    dsimp [v]
    omega
  have fg : 9*K ≤ (n-1)*(n-2) := by
    have lo := Nat.mul_le_mul_right (n-2) (show 1 ≤ n-1 by omega)
    rw [Nat.one_mul] at lo
    omega
  have err : K*(8*n+10) ≤ v := by
    calc
      _ ≤ K*(9*n) := Nat.mul_le_mul_left K (by omega)
      _ = n*(9*K) := by rw [Nat.mul_comm K (9*n), Nat.mul_assoc, Nat.mul_left_comm 9 n]
      _ ≤ _ := Nat.mul_le_mul_left n fg
  calc
    54*K*u n = K*(54*u n) := by rw [Nat.mul_assoc, Nat.mul_left_comm 54 K]
    _ ≤ K*(5*v+(8*n+10)) := Nat.mul_le_mul_left K b
    _ = (5*K)*v+K*(8*n+10) := by rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm K 5]
    _ ≤ (5*K)*v+v := Nat.add_le_add_left err _
    _ = (5*K+1)*v := by rw [Nat.add_mul, Nat.one_mul]

/-- One deletion step for signed differences, allowing the hole count to exceed the edge count. -/
theorem signed_step (t r e h : Nat) (hr : r < 18)
    (localCap : (10+18*t+r)*e ≤ (13+18*t+r)*ev t (budget r) + (10+18*t+r)*h) :
    e ≤ ev t (budget (r+1)) + h := by
  have ⟨a,b⟩ := step t r hr
  rw [a] at localCap
  by_cases bad : ev t (budget (r+1))+h+1 ≤ e
  · have impossible := Nat.mul_le_mul_left (10+18*t+r) bad
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at impossible
    omega
  · omega

#print axioms all_orders
#print axioms precision
#print axioms signed_step
end FleetHelpers.SignedSeries
