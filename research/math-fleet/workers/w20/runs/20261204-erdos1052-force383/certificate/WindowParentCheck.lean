import Mathlib

/- Requires WindowCandidateSemantics and TerminalWindowParents. -/
namespace FleetCertificate

/-- Each affordable potential parent below T must be rejected by the
    one-sided compositeness screen. Odd cofactors above the entire support
    lower bound are deliberately not removed by a budget test. -/
def windowParentRow (composite : ℕ → Bool) (s : State) (T m : ℕ) (c : Choice) : Bool :=
  (List.range (T / (2 * c.value) + 1)).all (fun k =>
    if 0 < k ∧ 2 * k * c.value - 1 < T then
      composite (2 * k * c.value - 1) ||
        decide (k < m ∧ ¬ c.oddPart * FleetOddTerminalCost.oddCost (k - 1) ∣ s.budget)
    else true)

def windowParentChecks (composite : ℕ → Bool) (s : State) (T m : ℕ) : Bool :=
  ((rawChoices s).filter (choiceActive composite s)).all (fun c =>
    if c.value < T then windowParentRow composite s T m c else true)

theorem Witness.window_terminal_of_checks {s : State} (w : Witness s)
    (composite : ℕ → Bool) (sound : ∀ n, composite n = true → ¬ n.Prime)
    (gate : stepGate s = true) (T m : ℕ) (cap : T ≤ cutoff s + 1)
    (lower : ∀ r ∈ w.support, m ≤ r)
    (checks : windowParentChecks composite s T m = true) :
    ∀ i ∈ FleetTerminalWindow.window w.support T, ∀ q ∈ w.support, ¬ q ∣ i + 1 := by
  apply FleetTerminalWindow.all_terminal_of_no_first_edge w.support T w.primes_three
  intro q hq terminal i hi edge
  obtain ⟨hqR,hqT⟩ := FleetTerminalWindow.window_mem.mp hq
  obtain ⟨hiR,hiT⟩ := FleetTerminalWindow.window_mem.mp hi
  have facts : s.needDen < s.needNum ∧ cutoff s + 1 < 2 ^ exponentLimit ∧
      cutoff s < huge ∧ 3 < s.lower := of_decide_eq_true gate
  obtain ⟨c,hc,qvalue,dcost⟩ := w.window_terminal_choice composite sound gate q hqR terminal (by omega)
  have wrapped := all_true_of_mem _ _ checks hc
  have row : windowParentRow composite s T m c = true := by
    simpa only [qvalue, if_pos hqT] using wrapped
  have qp := (w.primes_three q hqR).1
  have ip := (w.primes_three i hiR).1
  have qlarge := (w.primes_three q hqR).2
  have ilarge := (w.primes_three i hiR).2
  obtain ⟨t,formt⟩ := edge
  have even : 2 ∣ i + 1 := by
    obtain ⟨j,hj⟩ := ip.odd_of_ne_two (by omega)
    exact ⟨j+1,by omega⟩
  rw [formt] at even
  have coprime : (2 : ℕ).Coprime q :=
    (Nat.coprime_primes Nat.prime_two qp).mpr (by omega)
  obtain ⟨k,hk⟩ := coprime.dvd_of_dvd_mul_left even
  have form : i + 1 = 2 * k * q := by rw [formt,hk]; ring
  have kpos : 0 < k := by
    by_contra! none
    have zero : k = 0 := by omega
    rw [zero] at form
    simp at form
  have kval : 2 * k * c.value - 1 = i := by rw [qvalue,← form]; omega
  have total : k * (2 * c.value) ≤ T := by
    rw [qvalue]
    calc
      k * (2 * q) = i + 1 := by rw [form]; ring
      _ ≤ T := by omega
  have dpos : 0 < 2 * c.value := by rw [qvalue]; omega
  have krange : k ∈ List.range (T / (2 * c.value) + 1) :=
    List.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le dpos).mpr total))
  have test := all_true_of_mem _ _ row krange
  have kcond : 0 < k ∧ 2 * k * c.value - 1 < T := ⟨kpos,by simpa only [kval] using hiT⟩
  have failed : k < m ∧ ¬ c.oddPart * FleetOddTerminalCost.oddCost (k-1) ∣ s.budget := by
    have live := composite_false_of_prime composite sound i ip
    simpa only [if_pos kcond, kval, live, Bool.false_or, decide_eq_true_eq] using test
  have qless : q < i := by
    have g := FleetMinimumTerminal.prime_successor_growth qp ip qlarge ilarge
      (show q ∣ i+1 from ⟨t,formt⟩)
    omega
  have zbig := w.reserved_large
  have zq : w.reserved ≠ q := by omega
  have zi : w.reserved ≠ i := by omega
  have tdiv : FleetOddTerminalCost.oddCost (k-1) ∣ k := by
    simpa only [Nat.sub_add_cancel kpos] using (FleetOddTerminalCost.oddCost_dvd (k-1))
  have paid := FleetTerminalWindow.parent_cofactor_budget w.support w.p s.exponent s.budget
    m w.reserved q i k (FleetOddTerminalCost.oddCost (k-1)) w.primes_three lower
    w.reserved_mem hqR hiR zq zi qless.ne w.seed_three w.reserve_three terminal
    kpos failed.1 tdiv (FleetOddTerminalCost.oddCost_coprime_two (k-1)) form w.balance
  rw [dcost] at failed
  exact failed.2 paid

end FleetCertificate
