module
prelude
public import SeedReturns
public import IntermediatePrimes
public import Init.Data.Nat.Coprime

public section
namespace EndpointSuccessors
open DirectReturnEndpointSieve

/-- The ordinary successor law, with 2 and the exceptional prime 53 excluded. -/
def OrdinarySuccessors (n : Nat) : Prop :=
  ∀ p, PrimeDivisors p → p ≠ 2 → p ≠ 53 → p ∣ n → p + 1 ∣ 2*n

/-- The paired successor law at the two distinct primes needed in the level-18 argument. -/
def PairFiveEleven (n : Nat) : Prop :=
  5 ∣ n → 11 ∣ n → (5 + 1) * (11 + 1) ∣ 2*n

/-- The general paired law specializes to the sole pair used below. -/
theorem pairFiveEleven_of_paired {n : Nat}
    (paired : ∀ p q, PrimeDivisors p → PrimeDivisors q → p ≠ 2 → p ≠ 53 →
      q ≠ 2 → q ≠ 53 → p ≠ q → p ∣ n → q ∣ n → (p+1)*(q+1) ∣ 2*n) :
    PairFiveEleven n :=
  paired 5 11 EndpointIntermediate.p5 EndpointIntermediate.p11
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem pass {d p n : Nat} (cop : Nat.Coprime d 2) (edge : d ∣ p + 1)
    (source : p + 1 ∣ 2*n) : d ∣ n :=
  cop.dvd_of_dvd_mul_left (Nat.dvd_trans edge source)

/-- The two successors 6 and 12 force 9 when the level-18 endpoint occurs. -/
theorem endpoint18_absent {n : Nat} (single : ¬9 ∣ n)
    (ordinary : OrdinarySuccessors n) (pair : PairFiveEleven n) : ¬210817253377 ∣ n := by
  intro root
  have first := ordinary 210817253377 DirectReturnEndpoints.prime18 (by decide) (by decide) root
  have at109 : 109 ∣ n := pass (by decide) (by decide) first
  have next := ordinary 109 EndpointIntermediate.p109 (by decide) (by decide) at109
  have at5 : 5 ∣ n := pass (by decide) (by decide) next
  have at11 : 11 ∣ n := pass (by decide) (by decide) next
  exact single ((show Nat.Coprime 9 2 by decide).dvd_of_dvd_mul_left
    (Nat.dvd_trans (show 9 ∣ (5+1)*(11+1) by decide) (pair at5 at11)))

/-- The level-24 endpoint forces the ordinary prime 17, whose successor is 18. -/
theorem endpoint24_absent {n : Nat} (single : ¬9 ∣ n)
    (ordinary : OrdinarySuccessors n) : ¬3453757685761 ∣ n := by
  intro root
  have first := ordinary 3453757685761 DirectReturnEndpoints.prime24 (by decide) (by decide) root
  have at614 : 614766409 ∣ n := pass (by decide) (by decide) first
  have next := ordinary 614766409 EndpointIntermediate.p614766409 (by decide) (by decide) at614
  have at17 : 17 ∣ n := pass (by decide) (by decide) next
  have last := ordinary 17 EndpointIntermediate.p17 (by decide) (by decide) at17
  exact single (pass (by decide) (by decide) last)

theorem residue18_forbidden {n t : Nat} (single : ¬9 ∣ n)
    (ordinary : OrdinarySuccessors n) (pair : PairFiveEleven n)
    (seed : 53^(2^18*t)+1 ∣ 2*n) : t%402102 ≠ 201051 := by
  intro hit
  have hd := Nat.dvd_trans ((DirectReturnSeeds.times18 t).2 hit) seed
  exact endpoint18_absent single ordinary pair
    ((show Nat.Coprime 210817253377 2 by decide).dvd_of_dvd_mul_left hd)

theorem residue24_forbidden {n t : Nat} (single : ¬9 ∣ n)
    (ordinary : OrdinarySuccessors n) (seed : 53^(2^24*t)+1 ∣ 2*n) :
    t%34310 ≠ 17155 := by
  intro hit
  have hd := Nat.dvd_trans ((DirectReturnSeeds.times24 t).2 hit) seed
  exact endpoint24_absent single ordinary
    ((show Nat.Coprime 3453757685761 2 by decide).dvd_of_dvd_mul_left hd)

private theorem odd_multiple_phase {T t : Nat} (T_odd : T % 2 = 1)
    (t_odd : t % 2 = 1) (div : T ∣ t) : t % (T * 2) = T := by
  obtain ⟨j, rfl⟩ := div
  rw [Nat.mul_mod, T_odd, Nat.one_mul, Nat.mod_mod] at t_odd
  rw [Nat.mul_mod_mul_left, t_odd, Nat.mul_one]

theorem multiplier18_forbidden {n t : Nat} (single : ¬9 ∣ n)
    (ordinary : OrdinarySuccessors n) (pair : PairFiveEleven n)
    (seed : 53^(2^18*t)+1 ∣ 2*n) (odd : t%2 = 1) : ¬201051 ∣ t :=
  fun hd => residue18_forbidden single ordinary pair seed (odd_multiple_phase (by decide) odd hd)

theorem multiplier24_forbidden {n t : Nat} (single : ¬9 ∣ n)
    (ordinary : OrdinarySuccessors n) (seed : 53^(2^24*t)+1 ∣ 2*n)
    (odd : t%2 = 1) : ¬17155 ∣ t :=
  fun hd => residue24_forbidden single ordinary seed (odd_multiple_phase (by decide) odd hd)
end EndpointSuccessors
