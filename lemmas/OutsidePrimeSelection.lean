import Mathlib.Data.Nat.Factors
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-! The outside-prime choice in the repeated-53 cyclotomic argument.
The arithmetic assumptions on the unitary components are product divisibilities,
so the exclusion and injectivity arguments also apply to an identified
subfamily of the actual components. -/
namespace OutsidePrimeSelection

/-- Unitary component data needed for the successor selection. In the
application `source q` means `q ∈ n.primeFactors` and `c q = 1+q^v_q(n)`. -/
structure Supply (n R B : ℕ) (source : ℕ → Prop) (c : ℕ → ℕ) : Prop where
  pair : ∀ {q r}, source q → source r → q ≠ r → c q * c r ∣ 2*n
  simple : ∀ {s}, s.Prime → s ≠ 2 → s ≠ 53 → ¬ s^2 ∣ n
  binary : source 2
  five : source 5
  repeated : source 53
  rComponent : R ∣ c 53
  bComponent : B ∣ c 2
  fiveB : 5 ∣ B
  threeComponent : 3 ∣ c 5

/-- A chosen carrier prime whose half-successor fails to be a 53-power. -/
structure Carrier (source : ℕ → Prop) (c : ℕ → ℕ) (q : ℕ) : Prop where
  mem : source q
  modFour : q % 4 = 1
  neFive : q ≠ 5
  neRepeated : q ≠ 53
  ordinary : q+1 ∣ c q
  nonpower : ∀ j : ℕ, (q+1)/2 ≠ 53^j

/-- A prime divisor of an odd divisor of a square plus one is 1 modulo 4. -/
theorem carrier_mod_four {R x q : ℕ} (prime : q.Prime) (oddR : R % 2 = 1)
    (inside : q ∣ R) (square : R ∣ x^2+1) : q % 4 = 1 := by
  let : Fact q.Prime := ⟨prime⟩
  have neTwo : q ≠ 2 := by intro e; subst q; omega
  have odd := prime.eq_two_or_odd.resolve_left neTwo
  have hz := (ZMod.natCast_eq_zero_iff (x^2+1) q).mpr (inside.trans square)
  push_cast at hz
  have neThree := ZMod.mod_four_ne_three_of_sq_eq_neg_one (eq_neg_of_add_eq_zero_left hz)
  omega

/-- Construct the carrier interface directly from a prime of the odd
square-plus-one divisor R and the two excluded factors of R. -/
theorem carrier_of_prime {source : ℕ → Prop} {c : ℕ → ℕ} {q R x : ℕ}
    (prime : q.Prime) (oddR : R % 2 = 1) (inside : q ∣ R) (square : R ∣ x^2+1)
    (noFive : ¬ 5 ∣ R) (noRepeated : ¬ 53 ∣ R) (mem : source q)
    (ordinary : q+1 ∣ c q) (nonpower : ∀ j : ℕ, (q+1)/2 ≠ 53^j) : Carrier source c q :=
  ⟨mem, carrier_mod_four prime oddR inside square,
   fun e => noFive (e ▸ inside), fun e => noRepeated (e ▸ inside), ordinary, nonpower⟩

structure Outside (n R B q s : ℕ) : Prop where
  prime : s.Prime
  divisor : s ∣ (q+1)/2
  odd : Odd s
  inN : s ∣ n
  simple : ¬ s^2 ∣ n
  notR : ¬ s ∣ R
  notB : ¬ s ∣ B
  neThree : s ≠ 3
  neFive : s ≠ 5
  neRepeated : s ≠ 53

theorem other_prime_of_not_power {m : ℕ} (hm : m ≠ 0) (nonpower : ∀ j : ℕ, m ≠ 53^j) :
    ∃ s, s.Prime ∧ s ∣ m ∧ s ≠ 53 := by
  by_contra no
  apply nonpower m.primeFactorsList.length
  apply Nat.eq_prime_pow_of_unique_prime_dvd hm
  intro d prime divides
  by_contra diff
  exact no ⟨d,prime,divides,diff⟩

private theorem half_dvd {q : ℕ} (h : q % 4 = 1) : (q+1)/2 ∣ q+1 :=
  ⟨2, by omega⟩

/-- Two distinct components cannot each contain the same simple odd prime. -/
theorem no_double_supply {c : ℕ → ℕ} {n s q r : ℕ} (odd : Odd s)
    (squarefreeAt : ¬ s^2 ∣ n) (pair : c q * c r ∣ 2*n)
    (hq : s ∣ c q) (hr : s ∣ c r) : False := by
  have twice : s^2 ∣ 2*n := Nat.dvd_trans (by simpa [pow_two] using Nat.mul_dvd_mul hq hr) pair
  exact squarefreeAt ((odd.coprime_two_right.pow_left 2).dvd_of_dvd_mul_left twice)

theorem exists_outside {n R B : ℕ} {source : ℕ → Prop} {c : ℕ → ℕ} {q : ℕ}
    (supply : Supply n R B source c) (carrier : Carrier source c q) :
    ∃ s, Outside n R B q s := by
  have modq := carrier.modFour
  obtain ⟨s,hs,hsHalf,hs53⟩ := other_prime_of_not_power (by omega) carrier.nonpower
  have sne2 : s ≠ 2 := by
    intro eq
    subst s
    omega
  have odd := hs.odd_of_ne_two sne2
  have simple := supply.simple hs sne2 hs53
  have hsc : s ∣ c q := Nat.dvd_trans hsHalf (Nat.dvd_trans (half_dvd modq) carrier.ordinary)
  have from53 := supply.pair carrier.mem supply.repeated carrier.neRepeated
  have inN := odd.coprime_two_right.dvd_of_dvd_mul_left
    (Nat.dvd_trans hsc (Nat.dvd_trans (Nat.dvd_mul_right _ _) from53))
  have notB : ¬ s ∣ B := fun h =>
    no_double_supply odd simple (supply.pair carrier.mem supply.binary (by omega))
      hsc (Nat.dvd_trans h supply.bComponent)
  refine ⟨s,hs,hsHalf,odd,inN,simple,?_,notB,?_,?_,hs53⟩
  · exact fun h => no_double_supply odd simple from53 hsc (Nat.dvd_trans h supply.rComponent)
  · rintro rfl
    exact no_double_supply odd simple (supply.pair carrier.mem supply.five carrier.neFive)
      hsc supply.threeComponent
  · rintro rfl
    exact notB supply.fiveB

/-- Starting with distinct sector carriers, choose a distinct outside simple
odd prime for every sector, even when the carrier may have several successors. -/
theorem choose_injective {ι : Type*} {n R B : ℕ} {source : ℕ → Prop} {c : ℕ → ℕ}
    (supply : Supply n R B source c) (Q : ι → ℕ) (hQ : Function.Injective Q)
    (hc : ∀ i, Carrier source c (Q i)) :
    ∃ S : ι → ℕ, Function.Injective S ∧ ∀ i, Outside n R B (Q i) (S i) := by
  classical
  choose S hS using fun i => exists_outside supply (hc i)
  refine ⟨S,?_,hS⟩
  intro i j same
  by_contra diff
  have hi : S i ∣ c (Q i) := Nat.dvd_trans (hS i).divisor
    (Nat.dvd_trans (half_dvd (hc i).modFour) (hc i).ordinary)
  have hj : S j ∣ c (Q j) := Nat.dvd_trans (hS j).divisor
    (Nat.dvd_trans (half_dvd (hc j).modFour) (hc j).ordinary)
  rw [← same] at hj
  exact no_double_supply (hS i).odd (hS i).simple
    (supply.pair (hc i).mem (hc j).mem (fun e => diff (hQ e))) hi hj

end OutsidePrimeSelection
