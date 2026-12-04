import Mathlib

/- Depends on TerminalWindow and its local prerequisites. -/
open scoped BigOperators

namespace FleetTerminalWindow

/-- To establish that a whole interval contains no internal divisor edge, it
    suffices to exclude edges paid by its terminal vertices. The least
    counterexample would necessarily have such a smaller donor. -/
theorem all_terminal_of_no_first_edge (R : Finset ℕ) (T : ℕ)
    (primes : ∀ s ∈ R, s.Prime ∧ 3 < s)
    (no_edge : ∀ q ∈ window R T, (∀ x ∈ R, ¬ x ∣ q + 1) →
      ∀ i ∈ window R T, ¬ q ∣ i + 1) :
    ∀ i ∈ window R T, ∀ q ∈ R, ¬ q ∣ i + 1 := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi q hq edge
    obtain ⟨hiR, hiT⟩ := window_mem.mp hi
    have growth := FleetMinimumTerminal.prime_successor_growth
      (primes q hq).1 (primes i hiR).1 (primes q hq).2 (primes i hiR).2 edge
    have qlarge := (primes q hq).2
    have earlier : q < i := by omega
    have qwin := window_mem.mpr ⟨hq, earlier.trans hiT⟩
    exact no_edge q qwin (ih q earlier qwin) i hi edge

/-- For a terminal donor r and a distinct in-window prime i satisfying
    i+1=2kr, the odd part of k and the current terminal cost are spent
    together from D whenever k is below every remaining support prime. -/
theorem parent_cofactor_budget (R : Finset ℕ) (p v D m z r i k t : ℕ)
    (primes : ∀ s ∈ R, s.Prime ∧ 3 < s) (lower : ∀ s ∈ R, m ≤ s)
    (hz : z ∈ R) (hr : r ∈ R) (hi : i ∈ R)
    (zr : z ≠ r) (zi : z ≠ i) (ri : r ≠ i)
    (seed : 3 ∣ 2 ^ p + 1) (reserve : 3 ∣ z + 1)
    (terminal : ∀ q ∈ R, ¬ q ∣ r + 1)
    (kpos : 0 < k) (small : k < m) (td : t ∣ k)
    (odd : t.Coprime 2) (form : i + 1 = 2 * k * r)
    (balance : (2 ^ p + 1) * (∏ s ∈ R, (s + 1)) =
      2 ^ (p - v) * (9 * D) * (∏ s ∈ R, s)) :
    FleetOddTerminalCost.oddCost r * t ∣ D := by
  classical
  let d := FleetOddTerminalCost.oddCost r
  have dd : d ∣ r + 1 := FleetOddTerminalCost.oddCost_dvd r
  have ki : k ∣ i + 1 := ⟨2 * r, by rw [form]; ring⟩
  have spend : d * t ∣ (r + 1) * (i + 1) := Nat.mul_dvd_mul dd (td.trans ki)
  have sub : insert z (insert r ({i} : Finset ℕ)) ⊆ R :=
    Finset.insert_subset hz (Finset.insert_subset hr (Finset.singleton_subset_iff.mpr hi))
  have whole := Finset.prod_dvd_prod_of_subset (insert z (insert r ({i} : Finset ℕ))) R
    (fun s : ℕ => s + 1) sub
  have pair : (z + 1) * ((r + 1) * (i + 1)) ∣ ∏ s ∈ R, (s + 1) := by
    simpa [zr, zi, ri] using whole
  have spend3 : 3 * (d * t) ∣ ∏ s ∈ R, (s + 1) :=
    (Nat.mul_dvd_mul reserve spend).trans pair
  have spend9 : 9 * (d * t) ∣ (2 ^ p + 1) * (∏ s ∈ R, (s + 1)) := by
    have step := Nat.mul_dvd_mul seed spend3
    convert step using 1 <;> ring
  rw [balance] at spend9
  have tpos : 0 < t := Nat.pos_of_dvd_of_pos td kpos
  have tsmall : t < m := (Nat.le_of_dvd kpos td).trans_lt small
  have co : (9 * (d * t)).Coprime (∏ s ∈ R, s) := by
    apply Nat.Coprime.prod_right
    intro s hs
    have sp := (primes s hs).1
    have s3 := (primes s hs).2
    have slo := lower s hs
    have no_div : ¬ s ∣ t := by
      intro h
      have bound := Nat.le_of_dvd tpos h
      omega
    have ct : t.Coprime s := (sp.coprime_iff_not_dvd.mpr no_div).symm
    have cd : d.Coprime s :=
      (sp.coprime_iff_not_dvd.mpr (fun h => terminal s hs (h.trans dd))).symm
    have c3 : (3 : ℕ).Coprime s :=
      (Nat.coprime_primes Nat.prime_three sp).mpr (by omega)
    apply Nat.Coprime.mul_left
    · change (3 ^ 2).Coprime s
      exact c3.pow_left 2
    · exact cd.mul_left ct
  have cancelled := co.dvd_of_dvd_mul_right spend9
  have dyadic : d * t ∣ 2 ^ (p - v) * D := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 9)
    convert cancelled using 1 <;> ring
  have oddCost : d.Coprime 2 := FleetOddTerminalCost.oddCost_coprime_two r
  exact ((oddCost.mul_left odd).pow_right (p - v)).dvd_of_dvd_mul_left dyadic

end FleetTerminalWindow
