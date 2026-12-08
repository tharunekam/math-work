import Level24SeedArithmetic

/-! A recurring divisor of the common component's successor at dyadic levels
congruent to 24 modulo 36,137,304. -/

namespace CommonFactorOrbit

private def binary (b m : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel+1, e =>
    let r := binary b m fuel (e/2)
    ((r^2 % m) * (b^(e%2) % m)) % m

private theorem binary_correct (b m fuel e : Nat) (small : e < 2^fuel) :
    binary b m fuel e = b^e%m := by
  induction fuel generalizing e with
  | zero =>
    have z : e = 0 := by simpa using small
    simp [z, binary]
  | succ k ih =>
    rw [Nat.pow_succ] at small
    have half : e/2 < 2^k := by omega
    simp only [binary, ih _ half, ← Nat.pow_mod, ← Nat.mul_mod,
      ← Nat.pow_mul, ← Nat.pow_add]
    congr 2
    omega

private abbrev modulus := 44167205366
private abbrev order := 22083602682
private abbrev step := 36137304

set_option maxRecDepth 8000 in
private theorem period : 53^order % modulus = 1 :=
  (binary_correct 53 modulus 35 order (by decide)).symm.trans (by decide)

private theorem step_mod : 2^step % order = 11041801342 :=
  (binary_correct 2 order 26 step (by decide)).symm.trans (by decide)

private theorem exponent_cycle (j : Nat) : 2^(step*j+24) % order = 16777216 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show step*(j+1)+24 = (step*j+24)+step by unfold step; omega,
      Nat.pow_add, Nat.mul_mod, ih, step_mod]
    decide

private theorem reduce_exponent (e : Nat) : 53^e % modulus = 53^(e%order) % modulus := by
  have unitPower : 53^(order*(e/order)) % modulus = 1 := by
    rw [Nat.pow_mul, Nat.pow_mod, period, Nat.one_pow]
    decide
  calc
    _ = 53^(order*(e/order)+e%order) % modulus := by rw [Nat.div_add_mod]
    _ = _ := by rw [Nat.pow_add, Nat.mul_mod, unitPower, Nat.one_mul, Nat.mod_mod]

/-- The witness divides the successor of the common factor on the entire class. -/
theorem recurring_residue {k : Nat} (hk : k % step = 24) :
    53^(2^k) % modulus = 44167205363 := by
  have split : k = step*(k/step)+24 := by have := Nat.div_add_mod k step; omega
  rw [reduce_exponent, split, exponent_cycle]
  exact (binary_correct 53 modulus 25 16777216 (by decide)).symm.trans (by decide)

theorem recurring_successor {k : Nat} (hk : k % 36137304 = 24) :
    22083602683 ∣ (53^(2^k)+1)/2+1 := by
  have h := recurring_residue hk
  unfold modulus at h
  have split := Nat.div_add_mod (53^(2^k)) 44167205366
  refine ⟨53^(2^k)/44167205366+1, ?_⟩
  omega

end CommonFactorOrbit
