import Mathlib
namespace FleetCertificate

def coveredChildren (composite : ℕ → Bool) (gen : State → List Choice) (s : State) :
    Option (List State) :=
  if stepGate s then collectValidChildren (choiceActive composite s) (choiceValid s)
    (fun c => c.child s) (gen s) else none

private theorem coveredChildren_checked (composite : ℕ → Bool) (gen : State → List Choice)
    (s : State) (cs : List State) (h : coveredChildren composite gen s = some cs) :
    stepGate s = true ∧
    (gen s).all (fun c => if choiceActive composite s c then choiceValid s c else true) = true ∧
    ((gen s).filter (choiceActive composite s)).map (fun c => c.child s) = cs := by
  unfold coveredChildren at h
  cases gate : stepGate s with
  | false => simp [gate] at h
  | true =>
    simp only [gate, if_true, collectValidChildren_eq] at h
    split at h
    next ok => exact ⟨rfl,ok,Option.some.inj h⟩
    next => contradiction

theorem coveredChildren_sound (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime) (gen : State → List Choice)
    (covers : ∀ s d a, d ∈ divisorList s.tokens → 0 < a → a ≤ exponentLimit →
      s.lower ≤ d * 2^a - 1 → d * 2^a - 1 ≤ cutoff s → (d * 2^a - 1).Prime →
      (⟨d,a⟩ : Choice) ∈ gen s) (s : State) (cs : List State)
    (accepted : coveredChildren composite gen s = some cs) (counterexample : Counterexample s) :
    ∃ t ∈ cs, Counterexample t := by
  obtain ⟨w⟩ := counterexample
  have parts := coveredChildren_checked composite gen s cs accepted
  have gate := parts.1
  have gateFacts : s.needDen < s.needNum ∧ cutoff s + 1 < 2 ^ exponentLimit ∧
      cutoff s < huge ∧ 3 < s.lower := of_decide_eq_true gate
  have nonempty : w.support.Nonempty := ⟨w.reserved, w.reserved_mem⟩
  let r := w.support.min' nonempty
  have member : r ∈ w.support := w.support.min'_mem nonempty
  have minimum : ∀ q ∈ w.support, r ≤ q := fun q hq => w.support.min'_le q hq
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
  have raw : c ∈ gen s := covers s d a enumerated apos (by omega)
      (by simpa only [← value, c, Choice.value] using (w.support_primes r member).2)
      (by simpa only [← value, c, Choice.value] using upper)
      (by simpa only [← value, c, Choice.value] using (w.support_primes r member).1)
  have live : composite r = false := composite_false_of_prime composite sound r
    (w.support_primes r member).1
  have abundant := w.choice_abundance r a d member dpos form
  have active : choiceActive composite s c = true := by
    apply decide_eq_true
    rw [value]
    exact ⟨(w.support_primes r member).2, upper, live, abundant⟩
  have row := all_true_of_mem _ _ parts.2.1 raw
  have good : choiceValid s c = true := by simpa only [active, if_true] using row
  have valid := choice_valid_facts s c good
  have next := w.erase r a d (c.rest s) member small form dpos valid.2.2.1.symm
    valid.2.2.2.2 valid.2.2.2.1
    (fun q hq => by
      obtain ⟨ne, hq⟩ := Finset.mem_erase.mp hq
      have lower := minimum q hq
      omega)
  have belongs : c.child s ∈ cs := by
    rw [← parts.2.2]
    exact List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨raw, active⟩, rfl⟩
  refine ⟨c.child s, belongs, ?_⟩
  have same : c.child s = ⟨r :: c.rest s, s.exponent + a, r + 1⟩ := by
    simp only [Choice.child, value, c]
  rw [same]
  exact ⟨next⟩

end FleetCertificate
