import Mathlib

namespace MathFleet.W28

private theorem proper_factor_le_totient_gap {u t : ℕ}
    (hdiv : u ∣ t) (hlt : u < t) : u ≤ t - Nat.totient t := by
  have ht : t ≠ 0 := by omega
  have hsub := Nat.divisors_subset_properDivisors ht hdiv (ne_of_lt hlt)
  have hsum : u.divisors.sum Nat.totient ≤ t.properDivisors.sum Nat.totient :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; exact Nat.zero_le _)
  rw [Nat.sum_totient] at hsum
  have heq : t.totient + t.properDivisors.sum Nat.totient = t := by
    calc
      t.totient + t.properDivisors.sum Nat.totient =
          (insert t t.properDivisors).sum Nat.totient :=
        (Finset.sum_insert Nat.self_notMem_properDivisors).symm
      _ = t.divisors.sum Nat.totient := by rw [Nat.insert_self_properDivisors ht]
      _ = t := Nat.sum_totient t
  have hub : t.totient + u ≤ t :=
    (Nat.add_le_add_left hsum t.totient).trans_eq heq
  omega

private theorem prime_iff_small_totient_gap (t : ℕ) (ht : 2 ≤ t) :
    t.Prime ↔ (t - Nat.totient t) ^ 2 < t := by
  constructor
  · intro hp
    rw [Nat.totient_prime hp, show t - (t - 1) = 1 by omega]
    simpa using (show 1 < t by omega)
  · intro hgap
    by_contra hcomp
    obtain ⟨u, v, hu, hv, huv⟩ := (Nat.not_prime_iff_exists_mul_eq ht).mp hcomp
    have hdu : u ∣ t := ⟨v, huv.symm⟩
    have hdv : v ∣ t := ⟨u, by simpa only [Nat.mul_comm] using huv.symm⟩
    have hprod := Nat.mul_le_mul (proper_factor_le_totient_gap hdu hu)
      (proper_factor_le_totient_gap hdv hv)
    rw [huv, ← pow_two] at hprod
    omega

private theorem neutral_factor_identity (a b d t : ℕ) (hcop : d.Coprime t)
    (hcore : b * Nat.totient d = a * d) :
    b * Nat.totient (d * t) + a * d * (t - Nat.totient t) = a * (d * t) := by
  have hsum : Nat.totient t + (t - Nat.totient t) = t := by
    have := Nat.totient_le t
    omega
  rw [Nat.totient_mul hcop, ← Nat.mul_assoc, hcore, ← Nat.mul_add, hsum, Nat.mul_assoc]

private theorem neutral_small_gap_iff (a d t : ℕ) (ha : 0 < a) (hd : 0 < d)
    (ht : 2 ≤ t) :
    ((a * d * (t - Nat.totient t)) ^ 2 < a ^ 2 * (d * t) ↔ t.Prime ∧ d < t) := by
  let g := t - Nat.totient t
  have hc : 0 < a ^ 2 * d := by positivity
  change (a * d * g)^2 < a^2 * (d*t) ↔ _
  rw [show (a * d * g)^2 = (a^2*d) * (d*g^2) by ring,
    show a^2*(d*t) = (a^2*d)*t by ring, Nat.mul_lt_mul_left hc]
  have hg (hp : t.Prime) : g = 1 := by
    dsimp [g]
    rw [Nat.totient_prime hp]
    omega
  constructor
  · intro h
    have hle : g^2 ≤ d*g^2 := by
      simpa using Nat.mul_le_mul_right (g^2) (show 1 ≤ d from hd)
    have hp := (prime_iff_small_totient_gap t ht).mpr (lt_of_le_of_lt hle h)
    exact ⟨hp, by simpa [hg hp] using h⟩
  · rintro ⟨hp, hdt⟩
    simpa [hg hp] using hdt

theorem neutral_cofactor_packet :
    (∀ t : ℕ, 2 ≤ t → (t.Prime ↔ (t - Nat.totient t)^2 < t)) ∧
    (∀ a b d t : ℕ, d.Coprime t → b * Nat.totient d = a * d →
      b * Nat.totient (d * t) + a * d * (t - Nat.totient t) = a * (d * t)) ∧
    (∀ a d t : ℕ, 0 < a → 0 < d → 2 ≤ t →
      ((a * d * (t - Nat.totient t)) ^ 2 < a^2 * (d*t) ↔ t.Prime ∧ d<t)) :=
  ⟨prime_iff_small_totient_gap, neutral_factor_identity, neutral_small_gap_iff⟩

end MathFleet.W28
