import OMAReductions.R_Erdos1052_erdos_1052_R1

/-!
# The unitary divisor product with ordinary prime factors separated

When 53 is the unique repeated odd prime factor, each other odd prime contributes
its successor to the unitary divisor sum and contributes itself to the number.
-/

namespace Erdos1052.SplitForestDyadic

open scoped BigOperators

private theorem separateFactors {P : Finset ℕ} (f : ℕ → ℕ) {x y : ℕ}
    (hx : x ∈ P) (hy : y ∈ P) (hne : y ≠ x) :
    P.prod f = f x * f y * ((P.erase x).erase y).prod f := by
  have hym : y ∈ P.erase x := Finset.mem_erase.mpr ⟨hne, hy⟩
  calc
    _ = f x * (P.erase x).prod f := (Finset.mul_prod_erase _ _ hx).symm
    _ = f x * (f y * ((P.erase x).erase y).prod f) := by
      rw [Finset.mul_prod_erase _ _ hym]
    _ = _ := (Nat.mul_assoc _ _ _).symm

private theorem binaryFactor {n : ℕ} (h : IsUnitaryPerfect n) (h53 : 53 ∈ n.primeFactors) :
    2 ∈ n.primeFactors := by
  have balance := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h
  have hn : n ≠ 0 := h.2.ne'
  by_contra noTwo
  by_cases second : ∃ q ∈ n.primeFactors, q ≠ 53
  · obtain ⟨q, hq, hne⟩ := second
    have evenComponent (p) (hp : p ∈ n.primeFactors) :
        2 ∣ 1 + p ^ n.factorization p := by
      have odd := (Nat.mem_primeFactors.mp hp).1.odd_of_ne_two (fun he => noTwo (he ▸ hp))
      rw [Nat.add_comm, ← even_iff_two_dvd]
      exact (odd.pow (n := n.factorization p)).add_one
    have four : 4 ∣ 2 * n := by
      rw [← balance, separateFactors _ h53 hq hne]
      exact (Nat.mul_dvd_mul (evenComponent _ h53) (evenComponent _ hq)).trans
        (dvd_mul_right _ _)
    exact noTwo (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by omega, hn⟩)
  · have singleton : n.primeFactors = {53} := by
      ext q
      simp only [Finset.mem_singleton]
      exact ⟨fun hq => by
        by_contra hne
        exact second ⟨q, hq, hne⟩, fun he => he ▸ h53⟩
    have value := Nat.prod_primeFactors_pow_factorization hn
    simp only [singleton, Finset.prod_singleton] at value balance
    have hd := (Nat.mem_primeFactors.mp h53).2.1
    omega

/-- The unitary divisor identity with the binary and repeated prime powers separated.
The remaining list enumerates the ordinary prime divisors in any order. -/
theorem unitaryOrdinaryProduct {n : ℕ} (h : IsUnitaryPerfect n)
    (unique : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    {S : List ℕ} (nodup : S.Nodup)
    (cover : S.toFinset = (n.primeFactors.erase 2).erase 53) :
    (2 ^ n.factorization 2 + 1) * (53 ^ n.factorization 53 + 1) * (S.map Nat.succ).prod =
      2 * 2 ^ n.factorization 2 * 53 ^ n.factorization 53 * S.prod := by
  have hn : n ≠ 0 := h.2.ne'
  have h53 : 53 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, (by decide : 53 ∣ 53 ^ 2).trans ((unique 53).mpr rfl).2.2, hn⟩
  have h2 := binaryFactor h h53
  have fac (p) (hp : p ∈ (n.primeFactors.erase 2).erase 53) : n.factorization p = 1 := by
    obtain ⟨ne53, hp⟩ := Finset.mem_erase.mp hp
    obtain ⟨ne2, hp⟩ := Finset.mem_erase.mp hp
    obtain ⟨prime, divides, _⟩ := Nat.mem_primeFactors.mp hp
    have lo : 1 ≤ n.factorization p :=
      (prime.pow_dvd_iff_le_factorization hn).mp (by simpa using divides)
    have hi : ¬ 2 ≤ n.factorization p := fun ge =>
      ne53 ((unique p).mp ⟨prime, ne2, (prime.pow_dvd_iff_le_factorization hn).mpr ge⟩)
    omega
  have sumPart :
      (∏ p ∈ (n.primeFactors.erase 2).erase 53, (1 + p ^ n.factorization p)) =
        (S.map Nat.succ).prod := by
    rw [← List.prod_toFinset Nat.succ nodup, cover]
    exact Finset.prod_congr rfl fun p hp => by simp [fac p hp, Nat.add_comm]
  have prodPart : (∏ p ∈ (n.primeFactors.erase 2).erase 53, p ^ n.factorization p) = S.prod := by
    calc
      _ = S.toFinset.prod id := by
        rw [cover]
        exact Finset.prod_congr rfl fun p hp => by simp [fac p hp]
      _ = _ := by simpa using List.prod_toFinset id nodup
  have balance := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h
  have value := Nat.prod_primeFactors_pow_factorization hn
  rw [separateFactors _ h2 h53 (by decide), sumPart] at balance
  rw [separateFactors _ h2 h53 (by decide), prodPart] at value
  calc
    _ = 2 * n := by simpa only [Nat.add_comm 1] using balance
    _ = 2 * (2 ^ n.factorization 2 * 53 ^ n.factorization 53 * S.prod) :=
      congrArg (2 * ·) value
    _ = _ := by ac_rfl

end Erdos1052.SplitForestDyadic
