import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Associated

/-! For the next-prime-11 branch, every group of low support primes has an
outgoing edge. The floor and balance are the registered hypotheses of
@alanaut24. This statement retains the floor for arbitrary finite prefixes. -/
namespace MathFleet.W99.NextEleven

open scoped BigOperators

theorem source_above {a q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (E : (2 ^ a + 1) * 256 * (∏ p ∈ P, (p+1)) =
      2 ^ (a + 1) * 243 * (∏ p ∈ P, p))
    (floor : ∀ p ∈ P, p ∣ 2 ^ a + 1 → 2 ^ 81 ≤ p)
    (hq : q ∈ P) (hlt : q < 2 ^ 81) :
    ∃ r ∈ P, q ∣ r + 1 ∧ 2 * q ≤ r + 1 := by
  have hqp := (hP q hq).1
  have hgt := (hP q hq).2
  have hd : q ∣ ∏ p ∈ P, p := Finset.dvd_prod_of_mem id hq
  have hleft : q ∣ (2 ^ a + 1) * 256 * (∏ p ∈ P, (p+1)) := by
    rw [E]
    exact dvd_mul_of_dvd_right hd _
  have hu : q ∣ ∏ p ∈ P, (p+1) := by
    rcases hqp.dvd_mul.mp hleft with hcoeff | hsucc
    · rcases hqp.dvd_mul.mp hcoeff with hseed | h256
      · exact False.elim ((Nat.not_le_of_gt hlt) (floor q hq hseed))
      · have h2 := hqp.dvd_of_dvd_pow (show q ∣ 2 ^ 8 from h256)
        have := Nat.le_of_dvd (by decide : 0 < 2) h2
        omega
    · exact hsucc
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hqp.prime _).mp hu
  refine ⟨r, hr, hqr, ?_⟩
  obtain ⟨k, hk⟩ := hqr
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk
  have hk1 : k ≠ 1 := by
    rintro rfl
    simp only [Nat.mul_one] at hk
    have hrgt := (hP r hr).2
    have hrpar := (hP r hr).1.eq_two_or_odd
    have hqpar := hqp.eq_two_or_odd
    omega
  have hdbl := Nat.mul_le_mul_left q (show 2 ≤ k by omega)
  simpa [hk, Nat.mul_comm q 2] using hdbl

/-- A candidate support component wholly under the seed floor must cross its
upper boundary. A check may eliminate it as soon as every possible crossing
is forbidden, even if several primes in it share one large supplier. -/
theorem crosses_cut {a : ℕ} {P T : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (E : (2 ^ a + 1) * 256 * (∏ p ∈ P, (p+1)) =
      2 ^ (a + 1) * 243 * (∏ p ∈ P, p))
    (floor : ∀ p ∈ P, p ∣ 2 ^ a + 1 → 2 ^ 81 ≤ p)
    (hne : T.Nonempty) (sub : T ⊆ P) (small : ∀ p ∈ T, p < 2 ^ 81) :
    ∃ r ∈ P \ T, T.max' hne ∣ r+1 ∧ 2 * T.max' hne ≤ r+1 := by
  have hm := T.max'_mem hne
  have hp := sub hm
  obtain ⟨r,hr,hd,h2⟩ := source_above hP E floor hp (small _ hm)
  have hgt := (hP _ hp).2
  refine ⟨r, Finset.mem_sdiff.mpr ⟨hr, ?_⟩, hd, h2⟩
  intro hrT
  have := T.le_max' r hrT
  omega

#print axioms source_above
#print axioms crosses_cut
end MathFleet.W99.NextEleven
