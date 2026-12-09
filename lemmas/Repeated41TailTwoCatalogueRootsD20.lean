import Repeated41TailCatalogueRootWitnessD20
import Mathlib.Tactic.Ring

namespace Repeated41TailTwoCatalogueRootsD20

/-- A number larger than 5 in which 5 occurs at most once has a different prime divisor. -/
private theorem factor_nonfive {a : ℕ} (large : 5 < a) (no25 : ¬25 ∣ a) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 5 ∧ p ∣ a := by
  by_cases five : 5 ∣ a
  · obtain ⟨t, ht⟩ := five
    obtain ⟨p, prime, factor⟩ := Nat.exists_prime_and_dvd (show t ≠ 1 by omega)
    refine ⟨p, prime, ?_, dvd_trans factor (ht ▸ dvd_mul_left t 5)⟩
    rintro rfl
    obtain ⟨k, hk⟩ := factor
    exact no25 ⟨k, by omega⟩
  · obtain ⟨p, prime, factor⟩ := Nat.exists_prime_and_dvd (show a ≠ 1 by omega)
    exact ⟨p, prime, fun h => five (h ▸ factor), factor⟩

/-- At every prime index at least 2657, the two odd Aurifeuillian wings yield distinct
prime roots different from 5, without any assumption about support. -/
theorem exists_two_nonfive_roots {d : ℕ} (prime : d.Prime) (large : 2657 ≤ d) :
    ∃ p q : ℕ, p ≠ q ∧ p.Prime ∧ p ≠ 5 ∧ p ∣ 4 ^ d + 1 ∧
      q.Prime ∧ q ≠ 5 ∧ q ∣ 4 ^ d + 1 := by
  have nodiv : ¬2 ∣ d := fun h => ((Nat.dvd_prime prime).mp h).elim (by omega) (by omega)
  let k := d / 2
  have de : d = 2*k + 1 := by dsimp [k]; omega
  have hk : 2 ≤ k := by omega
  have hx : 4 ≤ 2 ^ k := (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hk)
  let n := 2 ^ k - 1
  have hx' : 2 ^ k = n + 1 := by dsimp [n]; omega
  have nlarge : 3 ≤ n := by omega
  let a := 2*(n*n) + 2*n + 1
  let b := 2*(n*n) + 6*n + 5
  have big_a : 5 < a := by dsimp [a]; omega
  have big_b : 5 < b := by dsimp [b]; omega
  have pow_rewrite : 4 ^ d = 4 * (2 ^ k)^4 := calc
    4 ^ d = (2 ^ 2) ^ d := rfl
    _ = 2 ^ (2 * d) := (pow_mul _ _ _).symm
    _ = 2 ^ (2 + k * 4) := by rw [show 2 * d = 2 + k * 4 by omega]
    _ = 4 * (2 ^ k)^4 := by rw [pow_add,pow_mul]; rfl
  have product : 4 ^ d + 1 = a*b := by rw [pow_rewrite, hx']; dsimp [a,b]; ring
  have diff : a + 2 ^ (k + 2) = b := by rw [pow_add, hx']; dsimp [a,b]; ring
  have ad : a ∣ 4 ^ d + 1 := product ▸ dvd_mul_right a b
  have bd : b ∣ 4 ^ d + 1 := product ▸ dvd_mul_left b a
  have no25 := (Repeated41TailCatalogueRootWitnessD20.single_five prime (by omega)).2
  obtain ⟨p, hp, pf, pa⟩ := factor_nonfive big_a (fun h => no25 (dvd_trans h ad))
  obtain ⟨q, hq, qf, qb⟩ := factor_nonfive big_b (fun h => no25 (dvd_trans h bd))
  refine ⟨p, q, ?_, hp, pf, dvd_trans pa ad, hq, qf, dvd_trans qb bd⟩
  rintro rfl
  have delta : p ∣ 2 ^ (k + 2) := (Nat.dvd_add_right pa).mp (diff ▸ qb)
  rcases (Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow delta) with one | two
  · exact hp.ne_one one
  · subst p
    dsimp [a] at pa
    omega

#print axioms exists_two_nonfive_roots
end Repeated41TailTwoCatalogueRootsD20
