import Mathlib

/- A supplied tail threshold may prune several candidate minima at once.
   This is an optional proof optimization, not used by the first official candidate.
   Assemble after StateSemantics and StepSemantics. -/
open scoped BigOperators Classical

namespace FleetCertificate

def State.raiseLower (s : State) (T : ℕ) : State := { s with lower := T }

def Witness.raiseLower {s : State} (w : Witness s) (T : ℕ)
    (large : 3 < T) (above : ∀ r ∈ w.support, T ≤ r) : Witness (s.raiseLower T) where
  p := w.p
  support := w.support
  reserved := w.reserved
  p_prime := w.p_prime
  p_large := w.p_large
  exponent_small := w.exponent_small
  lower_large := large
  token_primes := w.token_primes
  support_primes := fun r hr => ⟨(w.support_primes r hr).1, above r hr⟩
  reserved_mem := w.reserved_mem
  reserved_large := w.reserved_large
  seed_three := w.seed_three
  reserve_three := w.reserve_three
  unique_parent := w.unique_parent
  balance := w.balance

/-- The certified child corresponding to the actual minimum has minimum+1
    as its new lower limit. This refines the existing existential step lemma. -/
theorem Witness.children_at_minimum {s : State} (w : Witness s) (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime) (cs : List State)
    (accepted : children composite s = some cs) (r : ℕ) (member : r ∈ w.support)
    (minimum : ∀ q ∈ w.support, r ≤ q) :
    ∃ t ∈ cs, t.lower = r + 1 ∧ Counterexample t := by
  have gate := children_gate composite s cs accepted
  have gateFacts : s.needDen < s.needNum ∧ cutoff s + 1 < 2 ^ exponentLimit ∧
      cutoff s < huge ∧ 3 < s.lower := of_decide_eq_true gate
  have upper := w.minimum_le_cutoff r minimum gateFacts.1
  have small : r < huge := upper.trans_lt gateFacts.2.2.1
  have distinct : w.reserved ≠ r := by have := w.reserved_large; omega
  obtain ⟨a, d, apos, dpos, _dodd, form, divides⟩ :=
    FleetMinimumTerminal.minimum_dyadic_extraction w.p s.exponent s.budget w.support
      r w.reserved w.primes_three member minimum w.reserved_mem distinct
      w.seed_three w.reserve_three w.balance
  have enumerated : d ∈ divisorList s.tokens :=
    divisorList_complete s.tokens w.token_primes divides
  have powbound : 2 ^ a < 2 ^ exponentLimit := by
    have lower : 2 ^ a ≤ 2 ^ a * d := by
      simpa only [Nat.mul_one] using
        Nat.mul_le_mul_left (2 ^ a) (Nat.succ_le_of_lt dpos)
    rw [← form] at lower
    exact lower.trans_lt ((Nat.succ_le_succ upper).trans_lt gateFacts.2.1)
  have amax : a < exponentLimit := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp powbound
  let c : Choice := ⟨d, a⟩
  have value : c.value = r := by dsimp [c, Choice.value]; rw [Nat.mul_comm d]; omega
  have raw : c ∈ rawChoices s := rawChoices_complete s d a enumerated apos (by omega)
      (by simpa only [← value, c, Choice.value] using (w.support_primes r member).2)
      (by simpa only [← value, c, Choice.value] using upper)
  have live : composite r = false := composite_false_of_prime composite sound r
    (w.support_primes r member).1
  have abundant := w.choice_abundance r a d member dpos form
  have active : choiceActive composite s c = true := by
    apply decide_eq_true
    rw [value]
    exact ⟨(w.support_primes r member).2, upper, live, abundant⟩
  have valid := choice_valid_facts s c (choice_valid_of_children composite s cs accepted c raw active)
  have next := w.erase r a d (c.rest s) member small form dpos valid.2.2.1.symm
    valid.2.2.2.2 valid.2.2.2.1
    (fun q hq => by
      obtain ⟨ne, hq⟩ := Finset.mem_erase.mp hq
      have lower := minimum q hq
      omega)
  have same : c.child s = ⟨r :: c.rest s, s.exponent + a, r + 1⟩ := by
    simp only [Choice.child, value, c]
  refine ⟨c.child s, choice_child_mem composite s cs accepted c raw active, ?_, ?_⟩
  · rw [same]
  · rw [same]
    exact ⟨next⟩

/-- Check one raised-lower-bound leaf and all earlier branches. -/
theorem threshold_children_sound (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime) (s : State) (cs : List State)
    (accepted : children composite s = some cs) (T : ℕ) (large : 3 < T)
    (tail : ¬ Counterexample (s.raiseLower T))
    (early : ∀ t ∈ cs.filter (fun t => decide (t.lower ≤ T)), ¬ Counterexample t) :
    ¬ Counterexample s := by
  rintro ⟨w⟩
  have ne : w.support.Nonempty := ⟨w.reserved, w.reserved_mem⟩
  let r := w.support.min' ne
  have member : r ∈ w.support := w.support.min'_mem ne
  have minimum : ∀ q ∈ w.support, r ≤ q := fun q hq => w.support.min'_le q hq
  by_cases high : T ≤ r
  · exact tail ⟨w.raiseLower T large (fun q hq => high.trans (minimum q hq))⟩
  · obtain ⟨t, ht, low, bad⟩ := w.children_at_minimum composite sound cs accepted r member minimum
    have hit : decide (t.lower ≤ T) = true := decide_eq_true (by omega)
    exact early t (List.mem_filter.mpr ⟨ht, hit⟩) bad

end FleetCertificate
