import Init

/-! The modular exponentiation used by the Fermat filters in the H3 slab search.
[The original verifier](https://github.com/witeg4/open-math-agents/blob/034fdec6eba2c93598a0d676314e1681242430b4/research/erdos1052-cross-suppliers/even_abundance.py)
uses binary modular powering. This implementation reduces after each squaring.
It never forms a number to the full candidate-dependent exponent. -/
namespace WitegDonorFilter

def powStep (a m : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel + 1, e => (powStep a m fuel (e/2) ^ 2 * a ^ (e%2)) % m

private theorem reduced_square_mul (x b m : Nat) :
    ((x % m)^2 * b) % m = (x^2 * b) % m := by
  calc
    _ = (((x % m)^2) % m * (b % m)) % m := Nat.mul_mod _ _ _
    _ = ((x^2 % m) * (b % m)) % m := by rw [← Nat.pow_mod x 2 m]
    _ = _ := (Nat.mul_mod _ _ _).symm

theorem powStep_spec (fuel a m e : Nat) (enough : e < 2^fuel) :
    powStep a m fuel e = a^e % m := by
  induction fuel generalizing e with
  | zero =>
    have ez : e = 0 := by simpa using enough
    simp [ez, powStep]
  | succ fuel ih =>
    have half : e/2 < 2^fuel := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [Nat.pow_succ] using enough)
    have decomp : (a^(e/2))^2 * a^(e%2) = a^e := by
      rw [← Nat.pow_mul, ← Nat.pow_add]
      congr 1
      omega
    rw [powStep, ih _ half, reduced_square_mul, decomp]

def powMod (a e m : Nat) : Nat := powStep a m (e.log2+1) e

theorem powMod_spec (a e m : Nat) : powMod a e m = a^e % m := by
  apply powStep_spec
  by_cases h : e = 0
  · simp [h]
  · exact (Nat.log2_lt h).mp (Nat.lt_succ_self _)

def permitted (w p : Nat) : Bool :=
  decide (2100 ≤ p ∧ p ≠ w) &&
  [3,5,7,19].all (fun q => (p+1)%q != 0) &&
  [2,3,5,7,11].all (fun a => powMod a (p-1) p == 1)

/-- Soundness interface for the exact numeric predicate. Ordinary primality
supplies the five Fermat identities and the four saturated suppliers give
the four nondivisibilities. Every candidate satisfying those tests is kept. -/
theorem permitted_of_tests {w p : Nat} (large : 2100 ≤ p) (ne : p ≠ w)
    (saturated : ∀ q ∈ [3,5,7,19], ¬q ∣ p+1)
    (fermat : ∀ a ∈ [2,3,5,7,11], a^(p-1) % p = 1) :
    permitted w p = true := by
  simp only [permitted, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne, beq_iff_eq]
  refine ⟨⟨⟨large,ne⟩,?_⟩,?_⟩
  · intro q hq hzero
    exact saturated q hq (Nat.dvd_of_mod_eq_zero hzero)
  · intro a ha
    rw [powMod_spec,fermat a ha]

private theorem odd_power_mod_three (j : Nat) : 2 ^ (2*j+1) % 3 = 2 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 2*(j+1)+1 = (2*j+1)+2 by omega, Nat.pow_add, Nat.mul_mod, ih]

/-- A terminal p+1 = 2^k z with z congruent to two modulo three cannot
have odd k when p>3 is prime. This is the parity restriction in the
stronger upper bound for the omitted smooth triples. -/
theorem terminal_even_exponent {p z k : Nat} (hp : 3 < p)
    (prime : ∀ d, d ∣ p → d=1 ∨ d=p) (hz : z % 3 = 2)
    (terminal : p+1 = 2^k*z) : k % 2 = 0 := by
  by_cases even : k % 2 = 0
  · exact even
  · have odd : k = 2 * (k/2) + 1 := by omega
    have residue : 2^k % 3 = 2 :=
      (congrArg (fun n : Nat => 2^n % 3) odd).trans (odd_power_mod_three _)
    have h := congrArg (· % 3) terminal
    change (p+1)%3 = (2^k*z)%3 at h
    rw [Nat.mul_mod, residue, hz] at h
    have hdiv : 3 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    obtain h | h := prime 3 hdiv <;> omega

/-- For an arbitrary even multiple of z, 2z−1 is the only potential donor
below 4z−1. It is divisible by 3 for z = 2 mod 3. -/
theorem large_z_donor {p z : Nat} (hp : 3 < p) (hz : z % 3 = 2)
    (prime : ∀ d, d ∣ p → d=1 ∨ d=p) (supplies : 2*z ∣ p+1) :
    4*z ≤ p+1 := by
  obtain ⟨m, hm⟩ := supplies
  have hne : m ≠ 1 := by
    intro one
    rw [one, Nat.mul_one] at hm
    have hdiv : 3 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    obtain h | h := prime 3 hdiv <;> omega
  have mpos : m ≠ 0 := by intro zero; simp [zero] at hm
  have lower := Nat.mul_le_mul_left (2*z) (show 2 ≤ m by omega)
  calc
    4*z = 2*z*2 := by omega
    _ ≤ 2*z*m := lower
    _ = p+1 := hm.symm

end WitegDonorFilter
