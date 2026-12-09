import OMAReductions.R_oeis_a059958_R1_H2_R1

namespace WilsonHigher

open Finset OMA.S_oeis_a059958

/-- The numerical endpoint of the registered high-record window. -/
def witness : ℕ := 567969628457303709

/-- Exactly the witness conclusion of the registered high-record reduction at a single index. -/
def AtLevel (n : ℕ) : Prop :=
  ∀ m : ℕ, witness < m → n + 1 ≤ (m * (m + 1)).primeFactors.card →
    (∀ S : Finset ℕ, S.card = n → S ⊆ (m * (m + 1)).primeFactors →
      let D := ∏ p ∈ S, p
      D = m ∨ D = m + 1 ∨ 2 * m + 1 ≤ D) →
    ∃ r : ℕ, 1 ≤ r ∧ r < m ∧ ∃ S : Finset ℕ, S.card = n ∧
      (∀ p ∈ S, p.Prime) ∧ (∏ p ∈ S, p) ∣ r * (r + 1)

/-- A record attaining its threshold exactly supplies an earlier witness for every overshoot. -/
theorem atLevel_of_wilson (n : ℕ) (heq : a n = base n - 1) : AtLevel n := by
  intro m hw hcount _
  have hpos : 1 ≤ m := by omega
  have hn : n ≤ (m * (m + 1)).primeFactors.card := by omega
  have ham : a n ≤ m := Record23.least_le hpos hn
  have hexact := (Record23.eq_iff_exact n).mp heq
  change ((a n) * (a n + 1)).primeFactors.card = n at hexact
  have hsmall : a n < m := by
    by_contra! h
    have hsame : a n = m := Nat.le_antisymm ham h
    rw [← hsame] at hcount
    omega
  obtain ⟨hapos, hge⟩ := Record23.least_spec n
  change n ≤ ((a n) * (a n + 1)).primeFactors.card at hge
  obtain ⟨S, hsub, hcard⟩ := exists_subset_card_eq hge
  refine ⟨a n, hapos, hsmall, S, hcard, ?_, ?_⟩
  · exact fun p hp => (Nat.mem_primeFactors.mp (hsub hp)).1
  · exact (Finset.prod_dvd_prod_of_subset S _ id hsub).trans
      (((a n) * (a n + 1)).prod_primeFactors_dvd)

/-- The stock H2 establishes the lower endpoint of the stock H3 window. -/
theorem atLevel_iff_wilson (n : ℕ) (hn : 24 ≤ n)
    (checked : OMA.R_oeis_a059958_R1_H2_R1.H2) : AtLevel n ↔ a n = base n - 1 := by
  refine ⟨?_, atLevel_of_wilson n⟩
  intro witnesses
  obtain ⟨hpos, hge⟩ := Record23.least_spec n
  change n ≤ ((a n) * (a n + 1)).primeFactors.card at hge
  have hw : witness < a n := by
    by_contra! bounded
    have hlt := RecordSearch.no_level24_of_reject checked (a n) hpos bounded
    change ((a n) * (a n + 1)).primeFactors.card < 24 at hlt
    omega
  apply (Record23.eq_iff_exact n).mpr
  change ((a n) * (a n + 1)).primeFactors.card = n
  by_contra! h
  have overshoot : n + 1 ≤ ((a n) * (a n + 1)).primeFactors.card := by omega
  obtain ⟨r, hr, hsmall, S, hcard, hprime, hprod⟩ :=
    witnesses (a n) hw overshoot (OMA.R_oeis_a059958_R1_H2_R1.record_modulus_gap n)
  have hle := Record23.least_le hr (Record23.count_ge_of_prod_dvd hr S hprime hcard hprod)
  omega

theorem registered_shape :
    OMA.R_oeis_a059958_R1_H2_R1.H3 ↔ ∀ n : ℕ, 24 ≤ n → AtLevel n := by
  constructor
  · intro h n hn m hm ho hw
    exact h n m hn hm ho hw
  · intro h n m hn hm ho hw
    exact h n hn m hm ho hw

/-- Two checked finite Wilson equalities leave precisely the tail starting at index 26. -/
theorem tail_after_two (h24 : a 24 = base 24 - 1) (h25 : a 25 = base 25 - 1) :
    OMA.R_oeis_a059958_R1_H2_R1.H3 ↔ ∀ n : ℕ, 26 ≤ n → AtLevel n := by
  rw [registered_shape]
  constructor
  · intro h n hn
    exact h n (by omega)
  · intro h n hn
    by_cases hlow : n < 26
    · have alternatives : n = 24 ∨ n = 25 := by omega
      rcases alternatives with rfl | rfl
      · exact atLevel_of_wilson 24 h24
      · exact atLevel_of_wilson 25 h25
    · exact h n (by omega)

#print axioms atLevel_of_wilson
#print axioms atLevel_iff_wilson
#print axioms registered_shape
#print axioms tail_after_two
end WilsonHigher
