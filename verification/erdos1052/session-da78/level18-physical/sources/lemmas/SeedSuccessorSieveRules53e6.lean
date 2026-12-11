import Init

namespace SeedSuccessorSieve53e6

/-- Natural-number primality expressed using factorizations. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ a b : Nat, p = a * b → a = 1 ∨ b = 1

/-- The entries in the range test the divisors from 2 through the integer square root. -/
def trialPrime (p : Nat) : Bool :=
  decide (2 ≤ p) &&
    (List.range (p.sqrt - 1)).all (fun k => decide (p % (k + 2) ≠ 0))

theorem trialPrime_iff (p : Nat) :
    trialPrime p = true ↔
      2 ≤ p ∧ ∀ d : Nat, 2 ≤ d → d ≤ p.sqrt → ¬ d ∣ p := by
  simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨hp, h⟩
    refine ⟨hp, fun d hd hu dvd => ?_⟩
    have hm := h (d - 2) (by omega)
    have hd' : d - 2 + 2 = d := by omega
    rw [hd'] at hm
    exact hm (Nat.mod_eq_zero_of_dvd dvd)
  · rintro ⟨hp, h⟩
    refine ⟨hp, fun k hk hz => ?_⟩
    exact h (k + 2) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hz)

private theorem le_sqrt_of_sq_le {d p : Nat} (h : d * d ≤ p) : d ≤ p.sqrt := by
  apply Classical.byContradiction
  intro hn
  have hle : p.sqrt.succ ≤ d := by omega
  have := Nat.mul_le_mul hle hle
  have := Nat.lt_succ_sqrt p
  omega

theorem isPrime_of_trialPrime {p : Nat} (h : trialPrime p = true) : IsPrime p := by
  obtain ⟨hp, hd⟩ := (trialPrime_iff p).mp h
  refine ⟨hp, fun a b hab => ?_⟩
  apply Classical.byContradiction
  intro hn
  have ha : 2 ≤ a := by
    cases a with
    | zero => simp_all
    | succ a => omega
  have hb : 2 ≤ b := by
    cases b with
    | zero => simp_all
    | succ b => omega
  by_cases hle : a ≤ b
  · apply hd a ha
    · apply le_sqrt_of_sq_le
      rw [hab]
      exact Nat.mul_le_mul_left _ hle
    · exact ⟨b, hab⟩
  · apply hd b hb
    · apply le_sqrt_of_sq_le
      rw [hab]
      exact Nat.mul_le_mul_right _ (by omega)
    · exact ⟨a, by simpa [Nat.mul_comm] using hab⟩

def Ordinary (p : Nat) : Prop := 5 < p ∧ p ≠ 53 ∧ IsPrime p

private def ordinaryTest (p : Nat) : Bool :=
  decide (5 < p ∧ p ≠ 53) && trialPrime p

private theorem ordinary_of_test {p : Nat} (h : ordinaryTest p = true) : Ordinary p := by
  simp only [ordinaryTest, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, isPrime_of_trialPrime h.2⟩

/-- The arithmetic assumptions about the possible odd ordinary prime divisors of a seed. -/
structure Laws (S : Nat → Prop) : Prop where
  noSmall : ∀ {p q}, Ordinary p → S p → (q = 3 ∨ q = 5) → ¬ q ∣ p + 1
  closed : ∀ {p q}, Ordinary p → S p → Ordinary q → q ∣ p + 1 → S q
  noSquare : ∀ {p q}, Ordinary p → S p → 2 < q → q ≠ 53 → IsPrime q → ¬ q * q ∣ p + 1

/-- A witness divides p+1 and either is 3 or 5, is already excluded,
    or is the square of an odd prime other than 53. -/
def validStep (prev : List Nat) (p witness : Nat) : Bool :=
  let q := witness.sqrt
  ordinaryTest p &&
    (decide ((p + 1) % witness = 0) &&
      (decide (witness = 3 ∨ witness = 5) ||
        ((decide (witness ∈ prev) && ordinaryTest witness) ||
          (decide (2 < q ∧ q ≠ 53 ∧ q * q = witness) && trialPrime q))))

/-- Each successful step supplies one more excluded ordinary prime for later steps. -/
def certify (prev : List Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (p, w) :: rest => validStep prev p w && certify (p :: prev) rest

theorem validStep_sound {S : Nat → Prop} (laws : Laws S) {prev : List Nat} {p w : Nat}
    (hprev : ∀ a ∈ prev, ¬ S a) (h : validStep prev p w = true) : ¬ S p := by
  intro hs
  simp only [validStep, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  have hp := ordinary_of_test h.1
  have hd := Nat.dvd_of_mod_eq_zero h.2.1
  rcases h.2.2 with hsmall | hother
  · exact laws.noSmall hp hs hsmall hd
  · rcases hother with hprevw | hsq
    · exact hprev w hprevw.1 (laws.closed hp hs (ordinary_of_test hprevw.2) hd)
    · apply laws.noSquare hp hs hsq.1.1 hsq.1.2.1 (isPrime_of_trialPrime hsq.2)
      rwa [hsq.1.2.2]

theorem certify_sound {S : Nat → Prop} (laws : Laws S) {prev : List Nat}
    {steps : List (Nat × Nat)} (hprev : ∀ p ∈ prev, ¬ S p)
    (h : certify prev steps = true) : ∀ p ∈ steps.map Prod.fst, ¬ S p := by
  induction steps generalizing prev with
  | nil => simp
  | cons entry rest ih =>
    obtain ⟨p, w⟩ := entry
    simp only [certify, Bool.and_eq_true] at h
    have hp := validStep_sound laws hprev h.1
    have hprev' : ∀ a ∈ p :: prev, ¬ S a := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact hp
      · exact hprev a hmem
    intro a ha
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact hp
    · exact ih hprev' h.2 a hmem

end SeedSuccessorSieve53e6
