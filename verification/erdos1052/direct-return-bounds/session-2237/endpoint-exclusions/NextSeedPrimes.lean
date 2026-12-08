module
prelude
public import NextSeedBounds
public import NextSeedWitnesses
public import FactoredUnitary
public section

namespace NextSeedPrimes

/-- Membership in the arithmetic search after removing its first, impossible endpoint. -/
@[expose] def Eligible (k first q : Nat) : Prop :=
  q ≠ first ∧ ∃ t, NextSeedWitnesses.Witness k q t

/-- The smallest remaining level-18 seed prime, with positive witness 73437. -/
theorem least18 : Eligible 18 210817253377 308017102849 ∧
    ∀ q, Eligible 18 210817253377 q → 308017102849 ≤ q := by
  refine ⟨⟨by decide, 73437, NextSeedWitnesses.witness18⟩, ?_⟩
  rintro q ⟨different, t, prime, cls, ret, odd, hit⟩
  exact NextSeedBounds.lower18 prime cls ret different odd hit

/-- The smallest remaining level-24 seed prime, with positive witness 183513. -/
theorem least24 : Eligible 24 3453757685761 49261395836929 ∧
    ∀ q, Eligible 24 3453757685761 q → 49261395836929 ≤ q := by
  refine ⟨⟨by decide, 183513, NextSeedWitnesses.witness24⟩, ?_⟩
  rintro q ⟨different, t, prime, cls, ret, odd, hit⟩
  exact NextSeedBounds.lower24 prime cls ret different odd hit

/-- A seed prime of a factored unitary-perfect number clears the level-18 bound. -/
theorem unitary18 {n q t : Nat} (F : EndpointFactored.PrimePowerFactorization n)
    (unitary : F.UnitaryPerfect) (rep : EndpointFactored.OnlyRepeated53 n)
    (he : F.exponent 53 = 2^18*t) (w : NextSeedWitnesses.Witness 18 q t) :
    308017102849 ≤ q := by
  obtain ⟨prime, cls, ret, odd, hit⟩ := w
  apply NextSeedBounds.lower18 prime cls ret _ odd hit
  rintro rfl
  have twice := Nat.dvd_trans hit (EndpointFactored.seed_component F unitary rep he)
  exact EndpointFactored.endpoint18_absent F unitary rep
    ((show Nat.Coprime 210817253377 2 by decide).dvd_of_dvd_mul_left twice)

/-- A seed prime of a factored unitary-perfect number clears the level-24 bound. -/
theorem unitary24 {n q t : Nat} (F : EndpointFactored.PrimePowerFactorization n)
    (unitary : F.UnitaryPerfect) (rep : EndpointFactored.OnlyRepeated53 n)
    (he : F.exponent 53 = 2^24*t) (w : NextSeedWitnesses.Witness 24 q t) :
    49261395836929 ≤ q := by
  obtain ⟨prime, cls, ret, odd, hit⟩ := w
  apply NextSeedBounds.lower24 prime cls ret _ odd hit
  rintro rfl
  have twice := Nat.dvd_trans hit (EndpointFactored.seed_component F unitary rep he)
  exact EndpointFactored.endpoint24_absent F unitary rep
    ((show Nat.Coprime 3453757685761 2 by decide).dvd_of_dvd_mul_left twice)

end NextSeedPrimes
