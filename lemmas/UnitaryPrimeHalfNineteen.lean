import CanonicalHalves
import OutsidePrimePrimary
import PrimeHalfNineteen
import PrimeHalfNineteenSectors

/-! The blocked prime 19 detects components that are trivial modulo 11. -/

namespace UnitaryPrimeHalfNineteen

open Level24PrimeHalves (halfIter)
open OutsidePrimeBalance

theorem nineteen_not_dvd {n : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (unique : Unique53 n) (binary : padicValNat 2 n % 4 = 2) : ¬ 19 ∣ n := by
  have balance : Balance n := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul unit
  have aMod : n.factorization 2 % 4 = 2 := by
    rwa [Nat.factorization_def n Nat.prime_two]
  intro nineteen
  have mem19 : 19 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, nineteen, unit.2.ne'⟩
  have pair := pair_dvd balance (binary_mem unit.2.ne' aMod) mem19 (by decide)
  have first : 5 ∣ component n 2 := five_in_binary aMod
  have second : 5 ∣ component n 19 := by
    rw [ordinary_eq unit.2.ne' unique mem19 (by decide) (by decide)]
    decide
  have copies : 5^2 ∣ 2*n := (Nat.mul_dvd_mul first second).trans pair
  have square : 5^2 ∣ n := (by decide : Nat.Coprime (5^2) 2).dvd_of_dvd_mul_left copies
  exact (by decide : (5 : ℕ) ≠ 53) ((unique 5).mp ⟨by decide, by decide, square⟩)

/-- Both the global sixteen-step bound and the sharper bound for the seed's residue hold. -/
def HasCompositeSeed (n C : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ∣ C ∧ p ∣ n ∧ p%19 ≠ 1 ∧
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ PrimeHalfNineteen.bound (p%19) ∧ i ≤ 16 ∧
      (∀ j : ℕ, j < i → (halfIter j p).Prime) ∧ halfIter i p ∣ n ∧
      1 < halfIter i p ∧ ¬ (halfIter i p).Prime

theorem active_component {n k t C : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (unique : Unique53 n) (binary : padicValNat 2 n % 4 = 2)
    (hk : 2 ≤ k) (level : n.factorization 53 = 2^k*t) (gt : 1 < C)
    (active : C%19 ≠ 1) (sector : C ∣ ((53^(2^k))^t+1)/2) : HasCompositeSeed n C := by
  have balance : Balance n := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul unit
  have aMod : n.factorization 2 % 4 = 2 := by
    rwa [Nat.factorization_def n Nat.prime_two]
  have facts := OutsidePrimePrimary.facts unit.2.ne' balance unique aMod hk level
  obtain ⟨p, prime, inC, residue⟩ := PrimeHalfNineteen.prime_divisor_nonone 19 C (by decide) gt active
  have inR := inC.trans sector
  have inN := inR.trans facts.dvd_n
  have ne2 : p ≠ 2 := by
    intro e
    have h := Nat.mod_eq_zero_of_dvd (show 2 ∣ ((53^(2^k))^t+1)/2 from e ▸ inR)
    have ho := facts.odd_mod
    omega
  have ne3 : p ≠ 3 := fun e => facts.not_three (e ▸ inR)
  have ne5 : p ≠ 5 := fun e => facts.not_five (e ▸ inR)
  have ne53 : p ≠ 53 := fun e => facts.not_fiftythree (e ▸ inR)
  have ne4 : p ≠ 4 := by
    intro e
    rcases prime.2 2 2 (by omega) with h | h <;> omega
  have large : 5 < p := by have := prime.1; omega
  obtain ⟨i, pos, bound, chain, div, lower, comp⟩ := PrimeHalfNineteen.first_composite inN prime
    large ne53 residue (nineteen_not_dvd unit unique binary)
    (fun q pr qgt q53 qdvd => CanonicalHalves.half_dvd unit unique
      (UnitaryCommonSuccessors.elementary_iff_prime.mp pr) (by omega) q53 qdvd)
  exact ⟨p, UnitaryCommonSuccessors.elementary_iff_prime.mp prime, inC, inN, residue,
    i, pos, bound, bound.trans PrimeHalfNineteen.bound_le,
    fun j hj => UnitaryCommonSuccessors.elementary_iff_prime.mp (chain j hj), div, lower,
    fun pr => comp (UnitaryCommonSuccessors.elementary_iff_prime.mpr pr)⟩

theorem prime_power_components {n k t r e : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (unique : Unique53 n) (binary : padicValNat 2 n % 4 = 2)
    (hk : 2 ≤ k) (level : n.factorization 53 = 2^k*t) (odd : t%2 = 1)
    (rOdd : r%2 = 1) (rUnit : r%3 ≠ 0) (rClass : r%9 ≠ 1) (index_dvd : r^(e+1) ∣ t) :
    HasCompositeSeed n (PrimeHalfNineteenSectors.component k r e) := by
  have facts := PrimeHalfNineteenSectors.active (by omega : 0 < k) rOdd rUnit rClass odd index_dvd
  exact active_component unit unique binary hk level facts.1 facts.2.1 facts.2.2

end UnitaryPrimeHalfNineteen
