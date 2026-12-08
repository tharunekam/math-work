import SeedPrimeFactorRows
import SeedResidualComponent

/-! Deficits for the prime factors, counted with multiplicity, of the actual
integers `(53^m+1)/2` at the two level-18 exponents. -/

set_option exponentiation.threshold 1000000

namespace SeedPrimeProfile

open SeedPrimeFactorRows (half rows)

/-- Total 53-adic successor valuation over the multiplicity-counted prime factors. -/
def valuationSum (m : Nat) : Nat :=
  ((half m).primeFactorsList.map (fun q => (q+1).factorization 53)).sum

private theorem row_sum (m : Nat) : ((rows m).map Prod.snd).sum = valuationSum m := by
  simp [valuationSum, SeedPrimeFactorRows.rows, List.map_map, Function.comp_def]

/-- Since 53 is one modulo four, dividing its power plus one by two gives an odd number. -/
theorem half_odd (m : Nat) : ¬ 2 ∣ half m := by
  have residue : 53^m%4=1 := by
    simpa only [Nat.ModEq, one_pow, Nat.mod_eq_of_lt (by decide : 1<4)] using
      (show (53 : Nat) ≡ 1 [MOD 4] by decide).pow m
  have twice := SeedPrimeFactorRows.twice m
  rintro ⟨z,hz⟩
  omega

theorem prime_properties {m q : Nat} (degree : m=262144 ∨ m=786432)
    (hq : q.Prime) (divides : q ∣ half m) :
    1<q ∧ q ∣ 53^786432+1 ∧ q%524288=1 := by
  have positive : 0<m := by rcases degree with e | e <;> omega
  have neq2 : q ≠ 2 := by
    intro e
    subst q
    exact half_odd m divides
  have large : 2<q := by have h := hq.one_lt; omega
  have original : q ∣ 53^m+1 := by
    rw [← SeedPrimeFactorRows.twice]
    exact divides.trans (Nat.dvd_mul_left _ _)
  have ndiv : ¬q ∣ 53 := by
    intro h
    have pw : 53 ∣ 53^m := by
      simpa only [Nat.pow_one] using (Nat.pow_dvd_pow 53 (show 1≤m by omega))
    have one := (Nat.dvd_add_right (h.trans pw)).mp original
    have bound := Nat.le_of_dvd (by decide : 0<1) one
    omega
  apply SeedPrimeFactorRows.properties_of (m := m) (q := q) <;> assumption

/-- Each actual prime row has the required progression and factorization,
without an assumed residue class on the prime factors. -/
theorem row_data {m : Nat} (degree : m=262144 ∨ m=786432) :
    (∀ v ∈ rows m, 1<v.1 ∧ v.1 ∣ 53^786432+1 ∧ v.1%524288=1) ∧
    (∀ v ∈ rows m, ∃ c : Nat, v.1+1 = 2*c*53^v.2) := by
  have all : ∀ v ∈ rows m, 1<v.1 ∧ v.1 ∣ 53^786432+1 ∧ v.1%524288=1 := by
    intro v hv
    obtain ⟨hq,divides,_⟩ := SeedPrimeFactorRows.member hv
    exact prime_properties degree hq divides
  refine ⟨all, ?_⟩
  intro v hv
  obtain ⟨_,_,valuation⟩ := SeedPrimeFactorRows.member hv
  have dyadic := (all v hv).2.2
  have two : 2 ∣ v.1+1 := by omega
  rw [valuation]
  exact SeedPrimeFactorRows.form_of two

/-- The stronger triple estimate requires a lower bound only on the prime
divisors whose successors are indivisible by 53. -/
theorem component {m : Nat} (degree : m=262144 ∨ m=786432) :
    (m=262144 → valuationSum m + 41 ≤ m) ∧
    (m=786432 → valuationSum m + 43 ≤ m) ∧
    ((∀ q, q.Prime → q ∣ half m → ¬53 ∣ q+1 → 786432000000002 ≤ q) →
      m=786432 → valuationSum m + 46 ≤ m) := by
  have positive : 0<m := by rcases degree with e | e <;> omega
  obtain ⟨seed, form⟩ := row_data degree
  obtain ⟨pure, triple, stronger⟩ :=
    SeedResidualComponent.component positive seed form (SeedPrimeFactorRows.factorization m)
  rw [row_sum] at pure triple stronger
  refine ⟨pure, triple, ?_⟩
  intro high
  apply stronger
  intro p hp
  obtain ⟨prime, divides, valuation⟩ := SeedPrimeFactorRows.member hp
  apply high p prime divides
  intro dvd
  have positive := (by decide : Nat.Prime 53).factorization_pos_of_dvd (Nat.succ_ne_zero p) dvd
  change 0=(p+1).factorization 53 at valuation
  exact (Nat.ne_of_gt positive) valuation.symm

theorem pure : valuationSum 262144 + 41 ≤ 262144 := (component (Or.inl rfl)).1 rfl

theorem triple : valuationSum 786432 + 43 ≤ 786432 := (component (Or.inr rfl)).2.1 rfl

theorem triple_large
    (high : ∀ q, q.Prime → q ∣ half 786432 → ¬53 ∣ q+1 → 786432000000002 ≤ q) :
    valuationSum 786432 + 46 ≤ 786432 := (component (Or.inr rfl)).2.2 high rfl

end SeedPrimeProfile
