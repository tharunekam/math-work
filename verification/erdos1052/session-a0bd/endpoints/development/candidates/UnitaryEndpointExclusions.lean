import Unitary53OddPaths
import SeedReturns
import IntermediatePrimes

/-! Two endpoint primes and two odd-multiplier exclusions for the unique-53 case. -/
namespace UnitaryEndpointExclusions

private def vertices : List ℕ := [3, 5, 11, 17, 109, 614766409, 210817253377, 3453757685761]

private theorem ordinary : ∀ p ∈ vertices, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 := by
  intro p hp
  simp only [vertices, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, by decide⟩
  · exact ⟨Nat.prime_def.mpr EndpointIntermediate.p5, by decide, by decide⟩
  · exact ⟨Nat.prime_def.mpr EndpointIntermediate.p11, by decide, by decide⟩
  · exact ⟨Nat.prime_def.mpr EndpointIntermediate.p17, by decide, by decide⟩
  · exact ⟨Nat.prime_def.mpr EndpointIntermediate.p109, by decide, by decide⟩
  · exact ⟨Nat.prime_def.mpr EndpointIntermediate.p614766409, by decide, by decide⟩
  · exact ⟨Nat.prime_def.mpr DirectReturnEndpoints.prime18, by decide, by decide⟩
  · exact ⟨Nat.prime_def.mpr DirectReturnEndpoints.prime24, by decide, by decide⟩

-- Cross from the core-only seed module into this Mathlib context while the
-- multiplier is symbolic, before instantiating a large concrete exponent.
private theorem times18_bridge (t : ℕ) :
    210817253377 ∣ 53^(2^18*t)+1 ↔ t%402102 = 201051 :=
  DirectReturnSeeds.times18 t

private theorem times24_bridge (t : ℕ) :
    3453757685761 ∣ 53^(2^24*t)+1 ↔ t%34310 = 17155 :=
  DirectReturnSeeds.times24 t

variable {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)

include unique

private theorem simple : ∀ p ∈ vertices, p.Prime ∧ p ≠ 2 ∧ ¬p^2 ∣ n := by
  intro p hp
  obtain ⟨prime, p2, p53⟩ := ordinary p hp
  exact ⟨prime, p2, fun square => p53 ((unique p).mp ⟨prime, p2, square⟩)⟩

include h

theorem endpoint18_absent : ¬210817253377 ∣ n := by
  intro hn
  exact UnitaryOrdinaryPaths.collision h (simple unique)
    (q := 210817253377) (p := 5) (s := 11) (r := 3)
    [109, 5] [109, 11] (by decide) (by decide) hn
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)

theorem endpoint24_absent : ¬3453757685761 ∣ n := by
  intro hn
  exact UnitaryOrdinaryPaths.square h (simple unique)
    (q := 3453757685761) (p := 17) (r := 3)
    [614766409, 17] (by decide) (by decide) hn (by decide +kernel) (by decide)

theorem excluded18 : n.factorization 53 % (2 * (2^18 * 201051)) ≠ 2^18 * 201051 := by
  have modular : 210817253377 ∣ 53^(2^18 * 201051)+1 :=
    (times18_bridge 201051).2 (by decide)
  exact Unitary53OddPaths.meeting_paths h unique ordinary
    (m := 2^18 * 201051) (q := 210817253377) (p := 5) (s := 11) (r := 3)
    [109, 5] [109, 11] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) modular

theorem excluded24 : n.factorization 53 % (2 * (2^24 * 17155)) ≠ 2^24 * 17155 := by
  have modular : 3453757685761 ∣ 53^(2^24 * 17155)+1 :=
    (times24_bridge 17155).2 (by decide)
  exact Unitary53OddPaths.square_path h unique ordinary
    (m := 2^24 * 17155) (q := 3453757685761) (p := 17) (r := 3) [614766409, 17]
    (by decide) (by decide) (by decide +kernel) (by decide) modular

omit h unique in
private theorem phase_of_odd_multiple {s t d : ℕ} (hd : d % 2 = 1) (ht : t % 2 = 1)
    (dvd : d ∣ t) : (s*t) % (2*(s*d)) = s*d := by
  obtain ⟨j, rfl⟩ := dvd
  rw [Nat.mul_mod, hd, Nat.one_mul, Nat.mod_mod] at ht
  rw [← Nat.mul_assoc, Nat.mul_comm 2 (s*d), Nat.mul_mod_mul_left, ht, Nat.mul_one]

theorem multiplier18 {t : ℕ} (ht : Odd t) (he : n.factorization 53 = 2^18*t) :
    ¬201051 ∣ t := by
  intro hd
  have phase : (2^18*t) % (2*(2^18*201051)) = 2^18*201051 :=
    phase_of_odd_multiple (s := 2^18) (t := t) (d := 201051)
      (by decide) (Nat.odd_iff.mp ht) hd
  apply excluded18 h unique
  rw [he]
  exact phase

theorem multiplier24 {t : ℕ} (ht : Odd t) (he : n.factorization 53 = 2^24*t) :
    ¬17155 ∣ t := by
  intro hd
  have phase : (2^24*t) % (2*(2^24*17155)) = 2^24*17155 :=
    phase_of_odd_multiple (s := 2^24) (t := t) (d := 17155)
      (by decide) (Nat.odd_iff.mp ht) hd
  apply excluded24 h unique
  rw [he]
  exact phase

end UnitaryEndpointExclusions
