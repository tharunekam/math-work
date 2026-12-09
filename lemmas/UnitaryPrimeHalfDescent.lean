import CanonicalHalves
import SectorSeed
import PrimeHalfDescent
import Level24ActiveComponents

/-! The first composite half from an active component of a unitary perfect number. -/

namespace UnitaryPrimeHalfDescent

open Level24PrimeHalves (halfIter)

/-- Every ordinary prime divisor outside the identity class modulo eleven
has a first composite half among its first eight steps. Every earlier half
is prime, and the first composite itself still divides the unitary perfect number. -/
theorem first_composite {n p : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (unique : OutsidePrimeBalance.Unique53 n) (binary : padicValNat 2 n % 4 = 2)
    (prime : p.Prime) (start : p ∣ n) (gt : 5 < p) (ordinary : p ≠ 53)
    (active : p % 11 ≠ 1) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ 8 ∧ (∀ j : ℕ, j < i → (halfIter j p).Prime) ∧
      halfIter i p ∣ n ∧ 1 < halfIter i p ∧ ¬ (halfIter i p).Prime := by
  have absent := CanonicalHalves.eleven_not_dvd unit unique binary
  obtain ⟨i, pos, bound, before, dvd, large, composite⟩ :=
    PrimeHalfDescent.first_composite start
      (UnitaryCommonSuccessors.elementary_iff_prime.mpr prime) gt ordinary active absent
      (fun q qprime qgt q53 qdvd => CanonicalHalves.half_dvd unit unique
        (UnitaryCommonSuccessors.elementary_iff_prime.mp qprime) (by omega) q53 qdvd)
  exact ⟨i, pos, bound, fun j hj => UnitaryCommonSuccessors.elementary_iff_prime.mp (before j hj),
    dvd, large, fun prim => composite (UnitaryCommonSuccessors.elementary_iff_prime.mpr prim)⟩

/-- A prime seed divides both the indicated component and n. All halves before
the reported composite are prime, and that composite still divides n. -/
def HasCompositeSeed (n C : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ∣ C ∧ p ∣ n ∧ p % 11 ≠ 1 ∧
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ 8 ∧ (∀ j : ℕ, j < i → (halfIter j p).Prime) ∧
      halfIter i p ∣ n ∧ 1 < halfIter i p ∧ ¬ (halfIter i p).Prime

/-- This holds for every nonidentity divisor C of the odd primary component,
including all of its active cyclotomic factors. -/
theorem active_component {n k t C : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (unique : OutsidePrimeBalance.Unique53 n) (binary : padicValNat 2 n % 4 = 2)
    (hk : 2 ≤ k) (level : n.factorization 53 = 2^k * t)
    (gt : 1 < C) (active : C % 11 ≠ 1) (sector : C ∣ (((53^(2^k))^t+1)/2)) :
    HasCompositeSeed n C := by
  obtain ⟨p, prime, inC, inN, residue, large, ordinary⟩ :=
    SectorSeed.exists_unitary_seed unit unique binary hk level gt active sector
  exact ⟨p, prime, inC, inN, residue, first_composite unit unique binary prime inN large ordinary residue⟩

open Level24ActiveComponents (base)

/-- The explicit components at dyadic level 24. The factor with index one is
always present. The others are present when their respective indices divide t. -/
theorem level24_components {n t : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (unique : OutsidePrimeBalance.Unique53 n) (binary : padicValNat 2 n % 4 = 2)
    (level : n.factorization 53 = 2^24 * t) (odd : t % 2 = 1) :
    HasCompositeSeed n ((base+1)/2) ∧
      (5 ∣ t → HasCompositeSeed n ((base^5+1)/(base+1))) ∧
      (7 ∣ t → HasCompositeSeed n ((base^7+1)/(base+1))) := by
  have useComponent {C : ℕ} (facts : 1 < C ∧ C % 11 ≠ 1 ∧ C ∣ (Level24ActiveComponents.base ^ t + 1) / 2) :
      HasCompositeSeed n C := by
    have e : base = (53:ℕ)^(2^24) := by delta Level24ActiveComponents.base; rfl
    have sector := (congrArg (fun x : ℕ => C ∣ (x^t+1)/2) e).mp facts.2.2
    exact active_component (k := 24) (t := t) (C := C) unit unique binary
      (by decide : 2 ≤ 24) level facts.1 facts.2.1 sector
  exact ⟨useComponent (C := ((base+1)/2)) (Level24ActiveComponents.one odd),
    fun h => useComponent (C := ((base^5+1)/(base+1))) (Level24ActiveComponents.five odd h),
    fun h => useComponent (C := ((base^7+1)/(base+1))) (Level24ActiveComponents.seven odd h)⟩

end UnitaryPrimeHalfDescent
