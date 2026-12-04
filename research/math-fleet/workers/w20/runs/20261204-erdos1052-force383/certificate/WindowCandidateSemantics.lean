import Mathlib

/- Assemble after StepSemantics, TerminalSemantics, and TerminalWindowParents. -/

namespace FleetCertificate

/-- All eligible terminal primes, including those that need not be the actual
    support minimum, occur in the same finite candidate list. -/
theorem Witness.window_terminal_choice {s : State} (w : Witness s)
    (composite : ℕ → Bool) (sound : ∀ n, composite n = true → ¬ n.Prime)
    (gate : stepGate s = true) (r : ℕ) (member : r ∈ w.support)
    (terminal : ∀ q ∈ w.support, ¬ q ∣ r + 1) (upper : r ≤ cutoff s) :
    ∃ c ∈ (rawChoices s).filter (choiceActive composite s),
      c.value = r ∧ c.oddPart = FleetOddTerminalCost.oddCost r := by
  classical
  have facts : s.needDen < s.needNum ∧ cutoff s + 1 < 2 ^ exponentLimit ∧
      cutoff s < huge ∧ 3 < s.lower := of_decide_eq_true gate
  have small : r < huge := upper.trans_lt facts.2.2.1
  have distinct : r ≠ w.reserved := by have := w.reserved_large; omega
  have mem : r ∈ w.terminals :=
    Finset.mem_erase.mpr ⟨distinct, Finset.mem_filter.mpr ⟨member, terminal⟩⟩
  let d := FleetOddTerminalCost.oddCost r
  let a := (r + 1).factorization 2
  have dpos := FleetOddTerminalCost.oddCost_pos r
  have divides : d ∣ s.budget :=
    (Finset.dvd_prod_of_mem FleetOddTerminalCost.oddCost mem).trans w.terminal_odd_budget
  have form : r + 1 = 2 ^ a * d := (Nat.ordProj_mul_ordCompl_eq_self (r + 1) 2).symm
  have rp := (w.support_primes r member).1
  have large := (w.primes_three r member).2
  have two_div : 2 ∣ r + 1 := by
    obtain ⟨k, hk⟩ := rp.odd_of_ne_two (by omega)
    exact ⟨k + 1, by omega⟩
  have apos : 1 ≤ a := Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero r) two_div
  have dmem : d ∈ divisorList s.tokens := divisorList_complete s.tokens w.token_primes divides
  have powbound : 2 ^ a < 2 ^ exponentLimit := by
    have lower : 2 ^ a ≤ 2 ^ a * d := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2 ^ a) (Nat.succ_le_of_lt dpos)
    rw [← form] at lower
    exact lower.trans_lt ((Nat.succ_le_succ upper).trans_lt facts.2.1)
  have amax := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp powbound
  let c : Choice := ⟨d,a⟩
  have value : c.value = r := by dsimp [c, Choice.value]; rw [Nat.mul_comm d]; omega
  have raw : c ∈ rawChoices s := rawChoices_complete s d a dmem apos (by omega)
    (by simpa only [← value, c, Choice.value] using (w.support_primes r member).2)
    (by simpa only [← value, c, Choice.value] using upper)
  have active : choiceActive composite s c = true := by
    apply decide_eq_true
    rw [value]
    exact ⟨(w.support_primes r member).2, upper, composite_false_of_prime composite sound r rp,
      w.choice_abundance r a d member dpos form⟩
  exact ⟨c, List.mem_filter.mpr ⟨raw,active⟩, value, rfl⟩

/-- A checked common lower bound for the candidate list is a lower bound for
    the whole support, since it applies to the actual support minimum. -/
theorem Witness.support_lower_of_candidates {s : State} (w : Witness s)
    (composite : ℕ → Bool) (sound : ∀ n, composite n = true → ¬ n.Prime)
    (gate : stepGate s = true) (m : ℕ)
    (checked : ∀ c ∈ (rawChoices s).filter (choiceActive composite s), m ≤ c.value) :
    ∀ r ∈ w.support, m ≤ r := by
  classical
  have nonempty : w.support.Nonempty := ⟨w.reserved, w.reserved_mem⟩
  let q := w.support.min' nonempty
  have mem : q ∈ w.support := w.support.min'_mem nonempty
  have minimum : ∀ i ∈ w.support, q ≤ i := fun i hi => w.support.min'_le i hi
  have facts : s.needDen < s.needNum ∧ cutoff s + 1 < 2 ^ exponentLimit ∧
      cutoff s < huge ∧ 3 < s.lower := of_decide_eq_true gate
  have upper := w.minimum_le_cutoff q minimum facts.1
  have terminal := FleetMinimumTerminal.minimum_is_terminal w.support q w.primes_three mem minimum
  obtain ⟨c,hc,value,_⟩ := w.window_terminal_choice composite sound gate q mem terminal upper
  have mq : m ≤ q := value ▸ checked c hc
  exact fun r hr => mq.trans (minimum r hr)

end FleetCertificate
