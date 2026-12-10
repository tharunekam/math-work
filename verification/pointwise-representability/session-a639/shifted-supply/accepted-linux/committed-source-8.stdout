import Init

namespace PrimitiveSelector

/-- The sum of the first `t` powers of `b`, evaluated by Horner's rule. -/
private def geometric (b : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => geometric b t * b + 1

private theorem geometric_factor (h t : Nat) :
    (1 + h) ^ t = 1 + h * geometric (1 + h) t := by
  induction t with
  | zero => simp [geometric]
  | succ t ih =>
    rw [Nat.pow_succ, ih, geometric, Nat.add_mul, Nat.one_mul,
      Nat.mul_add h, Nat.mul_one]
    ac_rfl

private theorem geometric_mod {b q : Nat} (hb : b % q = 1)
    (t : Nat) : geometric b t % q = t % q := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have product : geometric b t * b % q = t % q := by
      rw [Nat.mul_mod, ih, hb, Nat.mul_one, Nat.mod_mod]
    rw [geometric, Nat.add_mod, product, ← Nat.add_mod]

/--
Raising a base of the form `1 + q^s*u` to an exponent not divisible by
`q` preserves the exact power of `q` dividing the base minus one. The gcd
hypothesis on `u` lets this argument also work for composite moduli.
-/
theorem exactPowerStep {q s u t : Nat} (hq : 1 < q) (hs : 0 < s)
    (unit : q.gcd u = 1) (exponent : ¬ q ∣ t) :
    q ^ s ∣ (1 + q ^ s * u) ^ t - 1 ∧ ¬ q ^ (s + 1) ∣ (1 + q ^ s * u) ^ t - 1 := by
  have positive : 0 < q ^ s := Nat.pow_pos (by omega)
  have divides : q ∣ q ^ s := by
    cases s with
    | zero => omega
    | succ r => rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _
  have residue : (1 + q ^ s * u) % q = 1 := by
    obtain ⟨v, hv⟩ := divides
    rw [hv, Nat.mul_assoc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]
  let g := geometric (1 + q ^ s * u) t
  have factor : (1 + q ^ s * u) ^ t - 1 = q ^ s * (u * g) := by
    rw [geometric_factor, Nat.add_sub_cancel_left, Nat.mul_assoc]
  refine ⟨⟨u*g, factor⟩, ?_⟩
  intro more
  rw [factor, Nat.pow_succ] at more
  have product := Nat.dvd_of_mul_dvd_mul_left positive more
  have cancel := Nat.dvd_gcd_mul_iff_dvd_mul.mpr product
  rw [unit, Nat.one_mul] at cancel
  have mod_t : t % q = 0 :=
    (geometric_mod residue t).symm.trans (Nat.mod_eq_zero_of_dvd cancel)
  exact exponent (Nat.dvd_of_mod_eq_zero mod_t)

private theorem divisibility_of_same_residue {x y m : Nat} (h : x % m = y % m) :
    m ∣ x ↔ m ∣ y := by
  constructor
  · intro hx
    exact Nat.dvd_of_mod_eq_zero (h.symm.trans (Nat.mod_eq_zero_of_dvd hx))
  · intro hy
    exact Nat.dvd_of_mod_eq_zero (h.trans (Nat.mod_eq_zero_of_dvd hy))

/--
For an edge from p to q in the prime chain, e is the positive shifted
exponent d-a. Equality of the two base residues modulo q^(s+1) suffices
to determine the exact power of q dividing the exponentiated difference.
-/
theorem shiftedOrderStep {q s p u e : Nat} (hq : 1 < q) (hs : 0 < s)
    (hp : 0 < p) (base : 25 ^ p % q ^ (s + 1) = (1 + q ^ s * u) % q ^ (s + 1))
    (unit : q.gcd u = 1) (old : p ∣ e) (next : ¬ q ∣ e / p) :
    q ^ s ∣ 25 ^ e - 1 ∧ ¬ q ^ (s + 1) ∣ 25 ^ e - 1 := by
  obtain ⟨t, rfl⟩ := old
  rw [Nat.mul_div_cancel_left _ hp] at next
  have powered : 25 ^ (p * t) % q ^ (s + 1) =
      (1 + q ^ s * u) ^ t % q ^ (s + 1) := by
    rw [Nat.pow_mul, Nat.pow_mod (25 ^ p), base, ← Nat.pow_mod]
  have pred : (25 ^ (p * t) - 1) % q ^ (s + 1) =
      ((1 + q ^ s * u) ^ t - 1) % q ^ (s + 1) := by
    obtain ⟨i, j, same⟩ := Nat.mod_eq_mod_iff.mp powered
    apply Nat.mod_eq_mod_iff.mpr
    have posLeft : 0 < 25 ^ (p * t) := Nat.pow_pos (by decide)
    have posRight : 0 < (1 + q ^ s * u) ^ t := Nat.pow_pos (by omega)
    exact ⟨i, j, by omega⟩
  have nested : q ^ s ∣ q ^ (s + 1) := by
    rw [Nat.pow_succ]; exact Nat.dvd_mul_right _ _
  have lower := congrArg (fun x => x % q ^ s) pred
  simp only [Nat.mod_mod_of_dvd _ nested] at lower
  have h := exactPowerStep hq hs unit next
  exact ⟨(divisibility_of_same_residue lower).mpr h.1,
    fun extra => h.2 ((divisibility_of_same_residue pred).mp extra)⟩

/--
The prime-chain specialization. The divisor characterization of primality
avoids any dependency on an external definition of prime numbers.
-/
theorem primeShiftedOrderStep {q s p u e : Nat} (hq : 1 < q)
    (prime : ∀ d, d ∣ q → d = 1 ∨ d = q) (hs : 0 < s) (hp : 0 < p)
    (base : 25 ^ p % q ^ (s + 1) = (1 + q ^ s * u) % q ^ (s + 1))
    (unit : ¬ q ∣ u) (old : p ∣ e) (next : ¬ q ∣ e / p) :
    q ^ s ∣ 25 ^ e - 1 ∧ ¬ q ^ (s + 1) ∣ 25 ^ e - 1 := by
  apply shiftedOrderStep hq hs hp base _ old next
  rcases prime (q.gcd u) (Nat.gcd_dvd_left q u) with one | equals
  · exact one
  · exact False.elim (unit (equals ▸ Nat.gcd_dvd_right q u))

end PrimitiveSelector
