import Init

namespace Repeated257.SemiprimeResidues

private theorem five_partner {p q : Nat} (h : 2 * p * q % 5 = 2)
    (hp : 5 ∣ p + 1) : 5 ∣ q + 1 := by
  have hp' : p % 5 = 4 := by omega
  rw [Nat.mul_mod (2*p) q 5, Nat.mul_mod 2 p 5, hp'] at h
  change (3 * (q % 5)) % 5 = 2 at h
  omega

/-- The two successor congruences use only the residues of the right-hand term. -/
theorem residues_of_balance {n p q : Nat} (h : 2 * p * q = n + 1)
    (h257 : n % 257 = 0) (h5 : n % 5 = 1) :
    ¬ (257 ∣ p + 1 ∧ 257 ∣ q + 1) ∧ (5 ∣ p + 1 ↔ 5 ∣ q + 1) := by
  have hm : (2 * p * q) % 257 = 1 := by
    rw [h, Nat.add_mod, h257]
  have hf : (2 * p * q) % 5 = 2 := by
    rw [h, Nat.add_mod, h5]
  constructor
  · rintro ⟨hp, hq⟩
    have hp' : p % 257 = 256 := by omega
    have hq' : q % 257 = 256 := by omega
    rw [Nat.mul_mod (2*p) q 257, Nat.mul_mod 2 p 257, hp', hq'] at hm
    exact (by decide : ¬ (((2 % 257) * 256 % 257) * 256) % 257 = 1) hm
  · exact ⟨five_partner hf, five_partner (by rwa [Nat.mul_right_comm 2 q p])⟩

/-- Every positive multiple-of-four exponent gives the same pair of congruences. -/
theorem residues_of_power {e p q : Nat} (he : 0 < e) (hfour : 4 ∣ e)
    (h : 2 * p * q = 257 ^ e + 1) :
    ¬ (257 ∣ p + 1 ∧ 257 ∣ q + 1) ∧ (5 ∣ p + 1 ↔ 5 ∣ q + 1) := by
  apply residues_of_balance h
  · cases e with
    | zero => omega
    | succ k => rw [Nat.pow_succ, Nat.mul_mod_left]
  · obtain ⟨k, hk⟩ := hfour
    rw [hk, Nat.pow_mul, Nat.pow_mod (257^4) k 5,
      show (257 : Nat)^4 % 5 = 1 from rfl, Nat.one_pow]

theorem level19_successor_residues {p q : Nat}
    (h : 2 * p * q = 257 ^ (2^19 : Nat) + 1) :
    ¬ (257 ∣ p + 1 ∧ 257 ∣ q + 1) ∧ (5 ∣ p + 1 ↔ 5 ∣ q + 1) :=
  residues_of_power (by decide) (by decide) h

/-- The divisor characterization of primality, expressed using only Init. -/
def PrimeByDivisors (r : Nat) : Prop :=
  1 < r ∧ ∀ d, d ∣ r → d = 1 ∨ d = r

private theorem has_prime_divisor (n : Nat) (hn : 1 < n) :
    ∃ r, PrimeByDivisors r ∧ r ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∀ d, d ∣ n → d = 1 ∨ d = n
    · exact ⟨n, ⟨hn, h⟩, Nat.dvd_refl n⟩
    · apply Classical.byContradiction
      intro hnone
      apply h
      intro d hd
      by_cases hd1 : d = 1
      · exact Or.inl hd1
      by_cases hdn : d = n
      · exact Or.inr hdn
      have hpos := Nat.pos_of_dvd_of_pos hd (by omega)
      have hle := Nat.le_of_dvd (by omega) hd
      obtain ⟨r, hr, hrd⟩ := ih d (by omega) (by omega)
      exact False.elim (hnone ⟨r, hr, Nat.dvd_trans hrd hd⟩)

/-- For odd roots, one root congruent to one modulo four already suffices.
The shared odd-prime hypothesis is supplied by the unitary product balance. -/
theorem coprime_half_successors {p q : Nat}
    (hp : p % 4 = 1) (hq : q % 2 = 1)
    (no257 : ¬ (257 ∣ p + 1 ∧ 257 ∣ q + 1))
    (only257 : ∀ r, PrimeByDivisors r → r % 2 = 1 →
      r ∣ p + 1 → r ∣ q + 1 → r = 257) :
    Nat.Coprime ((p + 1) / 2) ((q + 1) / 2) := by
  apply Nat.gcd_eq_one_iff.mpr
  intro d hdP hdQ
  have hpos := Nat.pos_of_dvd_of_pos hdP (by omega)
  apply Classical.byContradiction
  intro hne
  obtain ⟨r, hr, hrd⟩ := has_prime_divisor d (by omega)
  have hrP := Nat.dvd_trans hrd hdP
  have hrQ := Nat.dvd_trans hrd hdQ
  have hrOdd : r % 2 = 1 := by
    by_cases h2 : 2 ∣ r
    · have h2P := Nat.dvd_trans h2 hrP
      omega
    · omega
  have hrp : r ∣ p + 1 := Nat.dvd_trans hrP (Nat.div_dvd_of_dvd (by omega))
  have hrq : r ∣ q + 1 := Nat.dvd_trans hrQ (Nat.div_dvd_of_dvd (by omega))
  exact no257 (only257 r hr hrOdd hrp hrq ▸ And.intro hrp hrq)

private theorem five_excluded {p q : Nat} (hp : p % 4 = 1) (hq : q % 2 = 1)
    (cop : Nat.Coprime ((p + 1) / 2) ((q + 1) / 2))
    (paired : 5 ∣ p + 1 ↔ 5 ∣ q + 1) : (¬ 5 ∣ p + 1) ∧ (¬ 5 ∣ q + 1) := by
  have h : ¬ 5 ∣ p + 1 := by
    intro h5p
    have h5q := paired.mp h5p
    have hpHalf : 5 ∣ (p + 1) / 2 := by omega
    have hqHalf : 5 ∣ (q + 1) / 2 := by omega
    have hbad := (Nat.gcd_eq_one_iff.mp cop.gcd_eq_one) 5 hpHalf hqHalf
    exact (by decide : (5 : Nat) ≠ 1) hbad
  exact ⟨h, fun hq5 => h (paired.mpr hq5)⟩

/-- In the level-19 case the half-successors are coprime and neither
full successor can supply the prime five under the shared-prime constraint. -/
theorem level19_coprime_and_five_excluded {p q : Nat}
    (h : 2 * p * q = 257 ^ (2^19 : Nat) + 1)
    (hp : p % 4 = 1) (hq : q % 2 = 1)
    (only257 : ∀ r, PrimeByDivisors r → r % 2 = 1 →
      r ∣ p + 1 → r ∣ q + 1 → r = 257) :
    Nat.Coprime ((p + 1) / 2) ((q + 1) / 2) ∧
      (¬ 5 ∣ p + 1) ∧ (¬ 5 ∣ q + 1) := by
  obtain ⟨no257, paired⟩ := level19_successor_residues h
  have cop := coprime_half_successors hp hq no257 only257
  exact ⟨cop, five_excluded hp hq cop paired⟩

end Repeated257.SemiprimeResidues
