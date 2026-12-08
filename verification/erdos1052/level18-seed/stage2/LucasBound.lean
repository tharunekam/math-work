import Init

namespace LucasBound

def modulus : Nat := (53^262144 + 1) / 2

/-- The stage-one exponent includes each prime power at most 64. -/
def lcmThrough : Nat → Nat
  | 0 => 1
  | k+1 => Nat.lcm (lcmThrough k) (k+1)

theorem exponent64 : lcmThrough 64 = 1182266884102822267511361600 := by decide +kernel

/-- Canonical residue of x-y modulo a positive n. Reducing y before
subtracting keeps the natural-number subtraction from truncating. -/
def subMod (x y n : Nat) : Nat := (x + n - y % n) % n

/-- Scan the bits of e from most to least significant. The state is the pair
(V_j,V_{j+1}) for the processed prefix j, and V_0=2, V_1=p. -/
def trace (n p e : Nat) : Nat :=
  let bits := (List.range (e.log2 + 1)).reverse
  let value := bits.foldl (init := (2 % n, p % n)) fun (a,b) i =>
    let middle := subMod (a*b) p n
    if e.testBit i then (middle, subMod (b*b) 2 n) else (subMod (a*a) 2 n, middle)
  value.1

/-- Multiply coefficient pairs for 1,T using T² = 51T-1. -/
private def quadraticMul (n : Nat) (u v : Nat × Nat) : Nat × Nat :=
  let bd := u.2 * v.2
  (subMod (u.1 * v.1) bd n, (u.1 * v.2 + u.2 * v.1 + 51*bd) % n)

/-- Independently exponentiate T from low bits to high bits, starting at 1.
The traces of 1,T are 2,51 respectively. -/
def quadraticTrace (n e : Nat) : Nat :=
  let state := (List.range (e.log2+1)).foldl
    (init := (((1,0), (0,1)) : (Nat × Nat) × (Nat × Nat))) fun (acc, power) i =>
      (if e.testBit i then quadraticMul n acc power else acc, quadraticMul n power power)
  (2 * state.1.1 + 51 * state.1.2) % n

set_option exponentiation.threshold 262144
set_option maxRecDepth 10000

theorem trace_agreement_64 :
    trace modulus 51 (lcmThrough 64) = quadraticTrace modulus (lcmThrough 64) := by
  decide +kernel

theorem trace_fingerprint_64 :
    quadraticTrace modulus (lcmThrough 64) % 1000000007 = 11335602 := by decide +kernel

theorem stage_one_64 :
    Nat.gcd (subMod (trace modulus 51 (lcmThrough 64)) 2 modulus) modulus = 1 := by
  decide +kernel

/-- Every nontrivial divisor of this cofactor avoids the stage-one trace difference. -/
theorem no_common_divisor_64 {q : Nat} (hq : 1 < q) (factor : q ∣ modulus) :
    ¬ q ∣ subMod (trace modulus 51 (lcmThrough 64)) 2 modulus := by
  intro test
  have both := Nat.dvd_gcd test factor
  rw [stage_one_64] at both
  have := Nat.eq_one_of_dvd_one both
  omega

end LucasBound
