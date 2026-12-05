module

prelude
public import DecimalSeedBases
public import Init.Data.Nat.Div.Basic
import Init.Grind
import Init.GrindInstances.Ring.Nat
import Init.Data.Int.Linear
import Init.Omega
import Init.RCases

@[expose] public section
namespace A154258.Decimal

/-- The action of a I + b Q on a consecutive pair, where Q(x,y)=(y,x+y). -/
def actPair (a b : Nat) (v : Nat × Nat) : Nat × Nat :=
  (a*v.1+b*v.2, a*v.2+b*(v.1+v.2))

theorem actPair_square (a b : Nat) (v : Nat × Nat) :
    actPair a b (actPair a b v) =
      actPair (a*a+b*b) (2*a*b+b*b) v := by
  apply Prod.ext <;> simp only [actPair] <;> grind

private theorem six_steps (n : Nat) :
    fibPair (n+6) = actPair 5 8 (fibPair n) := by
  change fibPair (n+1+1+1+1+1+1) = _
  simp only [fibPair, actPair]
  cases fibPair n with
  | mk x y =>
    apply Prod.ext <;> simp <;> grind

/-- Q^(6 * 2^k) is an odd scalar matrix modulo 8 * 2^k.
The witnesses retain integer coefficients to justify the next squaring. -/
theorem binary_block_coefficients (k : Nat) :
    ∃ a b : Nat, ∀ n : Nat,
      fibPair (n + 6 * 2^k) =
        actPair (1 + 4 * 2^k + 8 * 2^k * a) (8 * 2^k * b) (fibPair n) := by
  induction k with
  | zero =>
    exact ⟨0,1, fun n => by simpa using six_steps n⟩
  | succ k ih =>
    obtain ⟨a,b,ha⟩ := ih
    let m := 2^k
    refine ⟨a + m*(1+2*a)*(1+2*a) + 4*m*b*b,
      (1+4*m+8*m*a)*b+4*m*b*b, ?_⟩
    intro n
    have step : n+6*2^(k+1) = (n+6*2^k)+6*2^k := by
      rw [Nat.pow_succ]
      omega
    rw [step, ha, ha, actPair_square]
    congr 1 <;> simp only [Nat.pow_succ, m] <;> grind

/-- Shifting an index by the binary period gives both possible lifts when
the original value is odd. This congruence holds for every index. -/
theorem binary_fibonacci_shift (k n : Nat) :
    (fibPair (n+6*2^k)).1 % (8*2^k) =
      ((1+4*2^k)*(fibPair n).1) % (8*2^k) := by
  obtain ⟨a,b,h⟩ := binary_block_coefficients k
  rw [h]
  change ((1+4*2^k+8*2^k*a)*(fibPair n).1+(8*2^k*b)*(fibPair n).2) % _ = _
  have regroup : (1+4*2^k+8*2^k*a)*(fibPair n).1+(8*2^k*b)*(fibPair n).2 =
      (1+4*2^k)*(fibPair n).1 + (8*2^k)*(a*(fibPair n).1+b*(fibPair n).2) := by grind
  rw [regroup, Nat.add_mul_mod_self_left]

end A154258.Decimal

#print axioms A154258.Decimal.binary_block_coefficients
#print axioms A154258.Decimal.binary_fibonacci_shift
