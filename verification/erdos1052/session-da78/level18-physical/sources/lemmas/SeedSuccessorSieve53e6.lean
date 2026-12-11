import SeedSieveCert53e6

/-! Transfer the verified ordinary-prime exclusions to a squarefree residual cofactor. -/

namespace SeedSuccessorSieve53e6

set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

theorem excluded_ordinary {S : Nat → Prop} (laws : Laws S) :
    ∀ p ∈ steps5000.map Prod.fst, ¬ S p :=
  certify_sound laws (by simp) certificate_verified

private theorem prime_steps {prev : List Nat} {steps : List (Nat × Nat)}
    (h : certify prev steps = true) : ∀ e ∈ steps, IsPrime e.1 := by
  induction steps generalizing prev with
  | nil => simp
  | cons entry tail ih =>
    rcases entry with ⟨p, w⟩
    obtain ⟨step, later⟩ := Bool.and_eq_true_iff.mp h
    have hp : trialPrime p = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp step).1).2
    intro e he
    rcases List.mem_cons.mp he with rfl | ht
    · exact isPrime_of_trialPrime hp
    · exact ih later e ht

private theorem remaining_primes : survivingPrimes.all trialPrime = true := by decide +kernel

/-- Ordinary prime factors of the cofactor belong to the support, and the
cofactor is squarefree. These conditions transfer the exclusions to c. -/
theorem passes_of_factors {S : Nat → Prop} (laws : Laws S) {c : Nat}
    (three : ¬ 3 ∣ c) (five : ¬ 5 ∣ c) (residual : ¬ 53 ∣ c)
    (factors : ∀ p, IsPrime p → p ∣ c → S p)
    (squarefree : ∀ p, IsPrime p → ¬ p*p ∣ c) : passes c = true := by
  have nonzero {d : Nat} (h : ¬ d ∣ c) : (c % d != 0) = true := by
    simpa using (fun z => h (Nat.dvd_of_mod_eq_zero z) : c % d ≠ 0)
  simp only [passes, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact nonzero three
    · exact nonzero five
    · exact nonzero residual
  · intro e he
    have prime := prime_steps certificate_verified e he
    exact nonzero (fun hd => excluded_ordinary laws e.1 (List.mem_map.mpr ⟨e, he, rfl⟩)
      (factors e.1 prime hd))
  · intro p hp
    exact nonzero (squarefree p (isPrime_of_trialPrime ((List.all_eq_true.mp remaining_primes) p hp)))

private def increasingFrom (prior : Nat) : List Nat → Bool
  | [] => true
  | p :: ps => decide (prior < p) && increasingFrom p ps

private theorem increasing_sound {ps : List Nat} {p : Nat} (h : increasingFrom p ps = true) :
    (∀ q ∈ ps, p < q) ∧ ps.Nodup := by
  induction ps generalizing p with
  | nil => simp
  | cons q qs ih =>
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp h
    have pq : p < q := of_decide_eq_true head
    obtain ⟨bound, distinct⟩ := ih tail
    constructor
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hs
      · exact pq
      · exact Nat.lt_trans pq (bound _ hs)
    · apply List.nodup_cons.mpr
      exact ⟨fun mem => (Nat.lt_irrefl q) (bound q mem), distinct⟩

private theorem ordered : increasingFrom 0 (steps5000.map Prod.fst) = true := by decide +kernel

theorem exclusion_count :
    steps5000.length = 634 ∧ (steps5000.map Prod.fst).Nodup ∧
    survivingPrimes.length = 31 :=
  ⟨by decide +kernel, (increasing_sound ordered).2, by decide +kernel⟩

end SeedSuccessorSieve53e6
