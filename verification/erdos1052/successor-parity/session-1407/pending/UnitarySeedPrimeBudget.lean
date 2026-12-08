import SeedPrimeFactorRows
import SeedResidualComponent
import UnitarySuccessorParity

/-! Level-18 deficits for the actual prime factors of a unitary-perfect integer's 53-component. -/

namespace UnitarySeedPrimeBudget

open SeedPrimeFactorRows (half rows)

/-- Each actual row has the required dyadic residue, an exact successor
factorization, and even 53-adic valuation. The row list includes multiplicity. -/
theorem input_rows {n m k : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ r, r.Prime ∧ r≠2 ∧ r^2∣n ↔ r=53)
    (degree : m=262144 ∨ m=786432) (decomp : n.factorization 53=m*k) (odd : Odd k)
    {v : ℕ × ℕ} (mem : v∈rows m) :
    (1<v.1 ∧ v.1∣53^786432+1 ∧ v.1%524288=1) ∧
    (∃ c : ℕ, v.1+1=2*c*53^v.2) ∧ v.2%2=0 := by
  obtain ⟨prime,divides,exactVal⟩ := SeedPrimeFactorRows.member mem
  have dvd := divides.trans (SeedPrimeFactorRows.half_dvd decomp odd)
  obtain ⟨mod12, parity⟩ := UnitarySuccessorParity.factors_of_53_component h unique prime
    (by simpa only [half,Nat.add_comm 1] using dvd)
  refine ⟨SeedPrimeFactorRows.properties degree prime divides mod12,?_,?_⟩
  · rw [exactVal]
    exact SeedPrimeFactorRows.form mod12
  · rwa [exactVal]

/-- For the genuine prime factors of the indicated 53-component, the sum
of the exact successor valuations leaves at least 42 or 44 valuation units. -/
theorem component {n m k : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ r, r.Prime ∧ r≠2 ∧ r^2∣n ↔ r=53)
    (degree : m=262144 ∨ m=786432) (decomp : n.factorization 53=m*k) (odd : Odd k) :
    (m=262144 → ((rows m).map Prod.snd).sum+42≤m) ∧
    (m=786432 → ((rows m).map Prod.snd).sum+44≤m) := by
  have data := fun (v : ℕ × ℕ) (hv : v ∈ rows m) =>
    input_rows h unique degree decomp odd hv
  have pos : 0<m := by omega
  have seed := fun v hv => (data v hv).1
  have form := fun v hv => (data v hv).2.1
  have even := fun v hv => (data v hv).2.2
  have factor := SeedPrimeFactorRows.factorization m
  exact SeedResidualComponent.even pos seed form factor even

/-- Under the stipulated larger progression bound, the corresponding genuine
prime-factor deficits are at least 42 and 46. -/
theorem component_large {n m k : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ r, r.Prime ∧ r≠2 ∧ r^2∣n ↔ r=53)
    (degree : m=262144 ∨ m=786432) (decomp : n.factorization 53=m*k) (odd : Odd k)
    (larger : ∀ p, (p,0) ∈ rows m → 786432000000002 ≤ p) :
    (m=262144 → ((rows m).map Prod.snd).sum+42≤m) ∧
    (m=786432 → ((rows m).map Prod.snd).sum+46≤m) := by
  have data := fun (v : ℕ × ℕ) (hv : v ∈ rows m) =>
    input_rows h unique degree decomp odd hv
  have pos : 0<m := by omega
  have pure := (component h unique degree decomp odd).1
  have triple := (SeedResidualComponent.component pos (fun v hv => (data v hv).1)
    (fun v hv => (data v hv).2.1) (SeedPrimeFactorRows.factorization m)).2.2 larger
  exact ⟨pure,triple⟩

end UnitarySeedPrimeBudget

