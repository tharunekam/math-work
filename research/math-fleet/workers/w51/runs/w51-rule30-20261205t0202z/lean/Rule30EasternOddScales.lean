import Rule30EasternFirstArrival

/-!
# The odd part of an eastern displacement preserves its first differing age

At a fixed observation depth, translation preserves equality of finite
records and a power of two is a period. In a word with such a period, if an
odd multiple of a displacement is a period then the displacement is itself a
period. The proof cancels one factor of two at a time and applies to every
finite vertical record.

In the Rule30PrizeKit module `Rule30RightPeriods` (revision `b388c9f`),
`rows_at_powers_of_two`, `column_continuity`, and `antiperiod` identify this
first differing age as one plus the common spatial zero-gap length. This
module works directly with finite vertical records in Formal Conjectures.
-/

namespace W51.EasternOddScales

open W51.EasternFirstArrival

private def Period (R p : ℕ) : Prop :=
  ∀ d r : ℕ, r ≤ R → trace (d+p) r = trace d r

private theorem shift_iff (R p d : ℕ) :
    (∀ r ≤ R, trace (d+p) r = trace d r) ↔ Period R p := by
  constructor
  · intro localRecord e
    have base : ∀ r ≤ R, trace p r = trace 0 r :=
      (common_shift p 0 d R).mp (by simpa [Nat.add_comm] using localRecord)
    simpa [Nat.add_comm] using (common_shift p 0 e R).mpr base
  · exact fun clock => clock d

private theorem multiple {R p : ℕ} (clock : Period R p) (k : ℕ) : Period R (k*p) := by
  induction k with
  | zero => intro d r _; simp
  | succ k ih =>
    intro d r hr
    rw [Nat.succ_mul, ← Nat.add_assoc, clock _ _ hr, ih _ _ hr]

private theorem odd_cancel (R a k p : ℕ)
    (oddPeriod : Period R (p*(2*a+1))) (powerPeriod : Period R (2^k*p)) :
    Period R p := by
  induction k generalizing p with
  | zero => simpa using powerPeriod
  | succ k ih =>
    have doubled : Period R (2*p) := by
      apply ih (2*p)
      · rw [show 2*p*(2*a+1) = 2*(p*(2*a+1)) by ring]
        exact multiple oddPeriod 2
      · rw [show 2^k*(2*p) = 2^(k+1)*p by rw [pow_succ]; ring]
        exact powerPeriod
    intro d r hr
    calc
      trace (d+p) r = trace ((d+p)+a*(2*p)) r := (multiple doubled a (d+p) r hr).symm
      _ = trace d r := by
        rw [show d+p+a*(2*p)=d+p*(2*a+1) by ring]
        exact oddPeriod d r hr

/-- Any odd multiple of a given eastern displacement has exactly the same
agreement lengths, measured at any common starting site. -/
theorem window_odd_factor (d p a R : ℕ) :
    (∀ r ≤ R, trace (d+p*(2*a+1)) r = trace d r) ↔
    (∀ r ≤ R, trace (d+p) r = trace d r) := by
  rw [shift_iff R (p*(2*a+1)) d, shift_iff R p d]
  constructor
  · intro clock
    have dyadic : Period R (2^R) := fun e r hr => dyadic_agreement e R r hr
    apply odd_cancel R a R p clock
    rw [Nat.mul_comm]
    exact multiple dyadic p
  · intro clock
    rw [Nat.mul_comm p (2*a+1)]
    exact multiple clock (2*a+1)

/-- The first disagreement for distances with a common power of two is the
same whenever their remaining factors are odd. -/
theorem first_disagreement_odd_factor (d p a r : ℕ)
    (before : ∀ j < r, trace (d+p) j = trace d j)
    (atAge : trace (d+p) r ≠ trace d r) :
    (∀ j < r, trace (d+p*(2*a+1)) j = trace d j) ∧
      trace (d+p*(2*a+1)) r ≠ trace d r := by
  have early (j : ℕ) (hj : j < r) : trace (d+p*(2*a+1)) j = trace d j :=
    (window_odd_factor d p a j).mpr (fun i hi => before i (by omega)) j (le_refl _)
  refine ⟨early, ?_⟩
  intro equalAt
  apply atAge
  apply (window_odd_factor d p a r).mp _ r (le_refl _)
  intro j hj
  rcases lt_or_eq_of_le hj with h | rfl
  · exact early j h
  · exact equalAt

/-- Removing the odd factor preserves the least differing age. -/
theorem firstMismatch_odd_factor (p a : ℕ) (hp : 0 < p) :
    firstMismatch (p*(2*a+1)) (Nat.mul_pos hp (by omega)) = firstMismatch p hp := by
  let q := p*(2*a+1)
  have hq : 0 < q := Nat.mul_pos hp (by omega)
  let k := firstMismatch p hp
  have before (j : ℕ) (hj : j < k) : trace (0+p) j = trace 0 j := by
    simpa only [Nat.zero_add] using (firstMismatch_min p hp j hj).symm
  have bad : trace (0+p) k ≠ trace 0 k := by
    simpa only [Nat.zero_add] using (Ne.symm (firstMismatch_spec p hp))
  have shifted := first_disagreement_odd_factor 0 p a k before bad
  change firstMismatch q hq = k
  rcases lt_trichotomy (firstMismatch q hq) k with h | h | h
  · have agree : trace q (firstMismatch q hq) = trace 0 (firstMismatch q hq) := by
      simpa only [Nat.zero_add, q] using shifted.1 _ h
    exact False.elim (firstMismatch_spec q hq agree.symm)
  · exact h
  · have agree := firstMismatch_min q hq k h
    exact False.elim (shifted.2 (by simpa only [Nat.zero_add, q] using agree.symm))

/-- The ages belonging to successive powers of two are strictly increasing. -/
theorem dyadic_strict : StrictMono (fun h : ℕ => firstMismatch (2^h) (Nat.two_pow_pos h)) := by
  apply strictMono_nat_of_lt_succ
  intro h
  have doubled := firstMismatch_double_strict (2^h) (Nat.two_pow_pos h)
  simpa only [Nat.pow_succ, Nat.mul_comm (2^h) 2] using doubled

/-- Two positive eastern gaps have the same first differing age exactly
when they have the same power of two in their odd-times-power-of-two forms. -/
theorem firstMismatch_classifies (i j a b : ℕ) :
    firstMismatch (2^i*(2*a+1)) (Nat.mul_pos (Nat.two_pow_pos i) (by omega)) =
    firstMismatch (2^j*(2*b+1)) (Nat.mul_pos (Nat.two_pow_pos j) (by omega)) ↔ i = j := by
  rw [firstMismatch_odd_factor (2^i) a (Nat.two_pow_pos _),
    firstMismatch_odd_factor (2^j) b (Nat.two_pow_pos _)]
  constructor
  · intro equal
    exact dyadic_strict.injective equal
  · rintro rfl
    rfl

end W51.EasternOddScales
