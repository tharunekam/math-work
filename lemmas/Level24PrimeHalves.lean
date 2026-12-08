import Level24SeedArithmetic
import ModThreeElementary

/-! An obstruction modulo 11 to consecutive prime halves at dyadic level 24. -/

namespace Level24PrimeHalves

open ModThreeElementary (IsPrime)

private theorem lift_residue (u a : Nat) :
    (1 + a * u) % 11 = (1 + a * (u % 11)) % 11 := by
  rw [Nat.add_mod 1 (a * u) 11, Nat.add_mod 1 (a * (u % 11)) 11,
      Nat.mul_mod a u 11, Nat.mul_mod a (u % 11) 11, Nat.mod_mod]

/-- All ten nonzero residues modulo 11 occur as a negative inverse power of two. -/
private theorem residue_table :
    ∀ r : Fin 11, r.val ≠ 0 → ∃ j : Fin 10, (1 + 2 ^ j.val * r.val) % 11 = 0 := by
  decide

theorem covers {p u : Nat} (hp : p = 1 + 512 * u) (hr : p % 11 ≠ 1) :
    ∃ j : Nat, j < 10 ∧ 11 ∣ 1 + 2 ^ j * u := by
  have nz : u % 11 ≠ 0 := by
    intro h
    apply hr
    rw [hp, lift_residue u 512, h] <;> decide
  let r : Fin 11 := ⟨u % 11, Nat.mod_lt _ (by decide)⟩
  obtain ⟨j, hj⟩ := residue_table r nz
  refine ⟨j.val, j.isLt, Nat.dvd_of_mod_eq_zero ?_⟩
  rw [lift_residue]
  exact hj

/-- Iterate the full map p ↦ (p+1)/2. Step zero is the original p. -/
def halfIter : Nat → Nat → Nat
  | 0, p => p
  | k + 1, p => halfIter k ((p + 1) / 2)

theorem halfIter_dyadic (s k u : Nat) :
    halfIter k (1 + 2 ^ (s + k) * u) = 1 + 2 ^ s * u := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change halfIter k ((1 + 2 ^ ((s + k) + 1) * u + 1) / 2) = _
    have step : (1 + 2 ^ ((s + k) + 1) * u + 1) / 2 = 1 + 2 ^ (s + k) * u := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ (s + k)) 2, Nat.mul_assoc]
      omega
    rw [step]
    exact ih

theorem multiple_in_chain {p u : Nat} (hp : p = 1 + 512 * u) (hr : p % 11 ≠ 1) :
    ∃ k : Nat, k ≤ 9 ∧ 11 ∣ halfIter k p := by
  obtain ⟨j, hj, hd⟩ := covers hp hr
  have sum : j + (9 - j) = 9 := by omega
  have eqn := halfIter_dyadic j (9 - j) u
  rw [sum] at eqn
  change halfIter (9 - j) (1 + 512 * u) = 1 + 2 ^ j * u at eqn
  exact ⟨9 - j, by omega, by rw [hp, eqn]; exact hd⟩

/-- The unitary application supplies the exclusion in the hypothesis: after a
prime prefix the next half still divides a number coprime to eleven. -/
theorem composite_by_eight {p u : Nat} (hp : p = 1 + 512 * u) (hr : p % 11 ≠ 1)
    (prime : IsPrime p)
    (exclude : ∀ k : Nat, k ≤ 9 → (∀ i : Nat, i < k → IsPrime (halfIter i p)) →
      ¬ 11 ∣ halfIter k p) :
    ∃ k : Nat, 1 ≤ k ∧ k ≤ 8 ∧ ¬ IsPrime (halfIter k p) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨k, hk, hd⟩ := multiple_in_chain hp hr
  apply exclude k hk ?_ hd
  intro i hi
  by_cases zero : i = 0
  · subst i
    exact prime
  · by_cases hpr : IsPrime (halfIter i p)
    · exact hpr
    · exact False.elim (no ⟨i, by omega, by omega, hpr⟩)

/-- Avoiding eleven through time eight leaves just two possible seed residues. -/
theorem surviving_seed {p u : Nat} (hp : p = 1 + 512 * u)
    (avoid : ∀ k : Nat, k ≤ 8 → ¬ 11 ∣ halfIter k p) :
    p % 11 = 1 ∨ p % 11 = 6 := by
  by_cases one : p % 11 = 1
  · exact Or.inl one
  right
  obtain ⟨k, hk, hd⟩ := multiple_in_chain hp one
  have eq9 : k = 9 := by
    by_cases h : k ≤ 8
    · exact False.elim (avoid k h hd)
    · omega
  have last := halfIter_dyadic 0 9 u
  simp only [Nat.zero_add, Nat.pow_zero, Nat.one_mul] at last
  rw [eq9, hp, last] at hd
  obtain ⟨z, hz⟩ := hd
  have residue : u % 11 = 10 := by omega
  rw [hp, lift_residue u 512, residue] <;> decide

/-- With t prime factors of residue six and the rest of residue one, the
sector residues 5, 9, 6 and 2 force at least 6, 4, 1 and 9 such factors. -/
theorem six_count_bounds (t : Nat) :
    (6 ^ t % 11 = 5 → 6 ≤ t) ∧ (6 ^ t % 11 = 9 → 4 ≤ t) ∧
    (6 ^ t % 11 = 6 → 1 ≤ t) ∧ (6 ^ t % 11 = 2 → 9 ≤ t) := by
  by_cases low : t < 9
  · have finite : ∀ i : Fin 9, (6 ^ i.val % 11 = 5 → 6 ≤ i.val) ∧
        (6 ^ i.val % 11 = 9 → 4 ≤ i.val) ∧ (6 ^ i.val % 11 = 6 → 1 ≤ i.val) ∧
        (6 ^ i.val % 11 = 2 → 9 ≤ i.val) := by decide
    exact finite ⟨t, low⟩
  · exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => by omega⟩

/-- Above the small exception 11, one of the first nine actual halves is composite. -/
theorem composite_half {p u : Nat} (hp : p = 1 + 512 * u) (hr : p % 11 ≠ 1)
    (hu : 10 < u) (prime : IsPrime p) :
    ∃ k : Nat, 1 ≤ k ∧ k ≤ 9 ∧ 11 < halfIter k p ∧ 11 ∣ halfIter k p ∧
      ¬ IsPrime (halfIter k p) := by
  obtain ⟨j, hj, hd⟩ := covers hp hr
  have sum : j + (9 - j) = 9 := by omega
  have eqn := halfIter_dyadic j (9 - j) u
  rw [sum] at eqn
  change halfIter (9 - j) (1 + 512 * u) = 1 + 2 ^ j * u at eqn
  rw [← hp] at eqn
  have pos : ∀ i : Nat, 0 < (2 : Nat) ^ i := by
    intro i
    induction i with
    | zero => decide
    | succ i ih => rw [Nat.pow_succ]; omega
  have lb := Nat.mul_le_mul_right u (pos j)
  simp only [Nat.one_mul] at lb
  have large : 11 < halfIter (9 - j) p := by omega
  have divides : 11 ∣ halfIter (9 - j) p := by rw [eqn]; exact hd
  have composite : ¬ IsPrime (halfIter (9 - j) p) := by
    intro h
    obtain ⟨z, hz⟩ := divides
    rcases h.2 11 z hz with a | b
    · omega
    · rw [b, Nat.mul_one] at hz
      omega
  have nz : 9 - j ≠ 0 := by
    intro zero
    rw [zero] at composite
    exact composite prime
  exact ⟨9 - j, by omega, by omega, large, divides, composite⟩

/-- A component whose product is not one modulo eleven has a prime divisor
with the same nonidentity property. No squarefreeness hypothesis is used. -/
theorem prime_divisor_nonone (M : Nat) : 1 < M → M % 11 ≠ 1 →
    ∃ p : Nat, IsPrime p ∧ p ∣ M ∧ p % 11 ≠ 1 := by
  refine Nat.strongRecOn M ?_
  intro N ih hN hr
  by_cases split : ∃ a b : Nat, 2 ≤ a ∧ 2 ≤ b ∧ N = a * b
  · obtain ⟨a, b, ha, hb, hab⟩ := split
    have la := Nat.mul_le_mul_left a hb
    have lb := Nat.mul_le_mul_right b ha
    have alt : a < N := by omega
    have blt : b < N := by omega
    by_cases ra : a % 11 = 1
    · have rb : b % 11 ≠ 1 := by
        intro h
        apply hr
        rw [hab, Nat.mul_mod, ra, h] <;> decide
      obtain ⟨p, hpr, hd, hres⟩ := ih b blt hb rb
      exact ⟨p, hpr, Nat.dvd_trans hd (hab ▸ Nat.dvd_mul_left b a), hres⟩
    · obtain ⟨p, hpr, hd, hres⟩ := ih a alt ha ra
      exact ⟨p, hpr, Nat.dvd_trans hd (hab ▸ Nat.dvd_mul_right a b), hres⟩
  · refine ⟨N, ⟨hN, ?_⟩, Nat.dvd_refl N, hr⟩
    intro a b hab
    by_cases ha : a = 1
    · exact Or.inl ha
    by_cases hb : b = 1
    · exact Or.inr hb
    have a0 : a ≠ 0 := by intro h; simp [h] at hab; omega
    have b0 : b ≠ 0 := by intro h; simp [h] at hab; omega
    exact False.elim (split ⟨a, b, by omega, by omega, hab⟩)

/-- The only closed computation here is 24 squarings reduced modulo 22. -/
theorem level24_residue : 53 ^ (2 ^ 24) % 22 = 9 := by
  rw [← Level24SeedArithmetic.squareResidue_eq 53 22 24] <;> decide

private theorem quotient_residue {x c : Nat} (n : Nat) (hx : x % 11 = 9)
    (h : (x + 1) * c = x ^ n + 1) :
    10 * (c % 11) % 11 = (9 ^ n + 1) % 11 := by
  have succRes : (x + 1) % 11 = 10 := by omega
  calc
    _ = (((x + 1) % 11) * (c % 11)) % 11 := by rw [succRes]
    _ = ((x + 1) * c) % 11 := (Nat.mul_mod ..).symm
    _ = (x ^ n + 1) % 11 := congrArg (fun t => t % 11) h
    _ = (9 ^ n + 1) % 11 := by
      rw [← Nat.mod_add_mod (x ^ n) 11 1, Nat.pow_mod x n 11, hx, Nat.mod_add_mod]

/-- Residues of C₁=(X+1)/2, C₅=(X⁵+1)/(X+1), and C₇=(X⁷+1)/(X+1).
The two supplied multiplication identities identify the exact integer quotients. -/
theorem component_residues {x c5 c7 : Nat} (hx : x % 22 = 9)
    (h5 : (x + 1) * c5 = x ^ 5 + 1) (h7 : (x + 1) * c7 = x ^ 7 + 1) :
    ((x + 1) / 2) % 11 = 5 ∧ c5 % 11 = 9 ∧ c7 % 11 = 6 := by
  have dec := Nat.mod_add_div x 22
  rw [hx] at dec
  have mod11 : x % 11 = 9 := by omega
  have r5 := quotient_residue 5 mod11 h5
  have r7 := quotient_residue 7 mod11 h7
  change 10 * (c5 % 11) % 11 = 2 at r5
  change 10 * (c7 % 11) % 11 = 5 at r7
  have tab5 : ∀ r : Fin 11, 10 * r.val % 11 = 2 → r.val = 9 := by decide
  have tab7 : ∀ r : Fin 11, 10 * r.val % 11 = 5 → r.val = 6 := by decide
  exact ⟨by omega, tab5 ⟨c5 % 11, Nat.mod_lt _ (by decide)⟩ r5,
    tab7 ⟨c7 % 11, Nat.mod_lt _ (by decide)⟩ r7⟩

end Level24PrimeHalves
