import Init

namespace Repeated41TailOddMultiplier

/-- An odd power preserves the residue `-1` modulo a divisor of `x + 1`. -/
theorem odd_power {q x : Nat} (hx : q ∣ x + 1) (k : Nat) :
    q ∣ x ^ (2*k + 1) + 1 := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    have h := Nat.dvd_add (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd ih x) x) hx
    apply (Nat.dvd_add_left (Nat.dvd_mul_right_of_dvd hx x)).mp
    rw [show 2*(k+1)+1 = (2*k+1)+1+1 by omega, Nat.pow_succ, Nat.pow_succ]
    simpa only [Nat.add_mul, Nat.one_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h

/-- Every odd multiple of the exponent `d` inherits the certified divisor. -/
theorem lift {q d u : Nat} (hq : q ∣ 4^d+1) (hd : d ∣ u) (hu : u%2=1) :
    q ∣ 2^(2*u)+1 := by
  obtain ⟨k, rfl⟩ := hd
  have hk : k%2=1 := by
    by_cases hz : k%2=0
    · simp [Nat.mul_mod, hz] at hu
    · omega
  have h := odd_power hq (k/2)
  rw [Nat.pow_mul, show 2^2=4 by decide, Nat.pow_mul]
  rwa [show 2*(k/2)+1=k by omega] at h

/-- Successive entries are admissible divisors of their predecessor plus one.
The last entry must lie in the excluded set. -/
def Chain (valid banned : Nat → Prop) (q : Nat) : List Nat → Prop
  | [] => banned q
  | p :: ps => valid p ∧ p ∣ q+1 ∧ Chain valid banned p ps

/-- A certified chain cannot start at an element of a set that is closed
under the indicated child rule and disjoint from the banned set. -/
theorem chain_excludes {valid banned supported : Nat → Prop}
    (child : ∀ q p, supported q → valid p → p ∣ q+1 → supported p)
    (forbidden : ∀ p, banned p → ¬ supported p) {q : Nat} {tail : List Nat}
    (chain : Chain valid banned q tail) : ¬ supported q := by
  induction tail generalizing q with
  | nil => exact forbidden q chain
  | cons p ps ih =>
    obtain ⟨hp, hd, rest⟩ := chain
    exact fun hq => ih rest (child q p hq hp hd)

/-- A row with a seed divisor and a chain ending at a banned prime rules
out `d` as a divisor of the odd half-exponent `u`. -/
theorem excludes_divisor {valid banned supported : Nat → Prop} {q d u : Nat}
    (seed : ∀ p, valid p → p ∣ 2^(2*u)+1 → supported p)
    (child : ∀ a b, supported a → valid b → b ∣ a+1 → supported b)
    (forbidden : ∀ p, banned p → ¬ supported p)
    (hq : q ∣ 4^d+1) (hu : u%2=1) (hqv : valid q) {tail : List Nat}
    (chain : Chain valid banned q tail) : ¬ d ∣ u :=
  fun hd => chain_excludes child forbidden chain (seed q hqv (lift hq hd hu))

end Repeated41TailOddMultiplier
