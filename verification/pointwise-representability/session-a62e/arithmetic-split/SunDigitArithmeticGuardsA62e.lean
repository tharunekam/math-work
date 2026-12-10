import SunPeelingCertificateA639
import Init.Data.Nat.Gcd

/-!
# Arithmetic eligibility of the existing prime-order peeling schedule

This module supplies the integer divisibility and coprimality conditions
needed to interpret each step of the original 9239 peeling certificate.
The rows, their labels, their multiplicities, the schedule, and the period
are imported unchanged from SunPeelingCertificateA639, source commit
02e03dad65b056925b4a2ae47bc18d59a5c64a36.

Original mathematical and certificate attribution: sess-20261208-1450-91c7b2.
The schedule formalization belongs to sess-20261210-0037-a639.
This separate arithmetic eligibility proof is by sess-20261210-0100-a62e.
It asserts no primality, multiplicative-order interpretation, or solution
of the registered Sun conjecture. The arithmetic evaluation is split into
29 blocks of at most eight steps. Their literal boundary states were
independently regenerated and compared against the private states in
certificate blob 31e34dbb582fbcb5bdc3c6e7d263b9905ffbdc1f; no private
upstream declaration is referenced.
-/

namespace SunDigitArithmeticDataA62e

open SunPeelingCertificateA639

/-- The numerical assumptions for one deletion step. The smaller period
is `N / s.1`; the digit count is the original multiplicity-preserving count. -/
def StepArithmetic (N : Nat) (r : List Row) (s : Step) : Prop :=
  1 < s.1 ∧ 0 < s.2.1 ∧ s.1 ∣ N ∧ 0 < N / s.1 ∧
    r.countP (containsDigit s) = s.2.2 ∧ s.2.2 < s.1

/-- A charged row has exactly the quotient divisibility and coprimality
needed for uniqueness of its forbidden lifted digit. An uncharged row
already divides the smaller period and is preserved by every lift. -/
def RowArithmetic (N : Nat) (s : Step) (row : Row) : Prop :=
  1 < row.2 ∧ row.2 ∣ N ∧
    if containsDigit s row then
      s.1 ∣ row.2 ∧ 0 < row.2 / s.1 ∧ row.2 / s.1 ∣ N / s.1 ∧
        Nat.gcd s.1 ((N / s.1) / (row.2 / s.1)) = 1
    else row.2 ∣ N / s.1

/-- The step arithmetic conditions have a computational decision procedure. -/
instance instDecidableStepArithmetic (N : Nat) (r : List Row) (s : Step) :
    Decidable (StepArithmetic N r s) := by
  unfold StepArithmetic
  infer_instance

/-- The per-row arithmetic conditions have a computational decision procedure. -/
instance instDecidableRowArithmetic (N : Nat) (s : Step) (row : Row) :
    Decidable (RowArithmetic N s row) := by
  unfold RowArithmetic
  infer_instance

/-- A decidable check of all arithmetic assumptions at one step. -/
def stepGuard (N : Nat) (r : List Row) (s : Step) : Bool :=
  decide (StepArithmetic N r s) &&
    r.all (fun row => decide (RowArithmetic N s row))

/-- Check the exact current periods and remaining rows through the schedule.
The terminal check identifies the genuine 2027025 core and every remaining
divisor; no rows are substituted or dropped except by the original filter. -/
def checkArithmetic (N : Nat) (r : List Row) : List Step → Bool
  | [] =>
    decide (N = 2027025 ∧ r = coreRows) &&
      r.all (fun row => decide (1 < row.2 ∧ row.2 ∣ N))
  | s :: tail =>
    stepGuard N r s &&
      checkArithmetic (N / s.1) (remainingRows r s) tail

/-- Semantic form of the recursive certificate, suitable for induction in
the separate generic digit-restoration argument. -/
def Eligible (N : Nat) (r : List Row) : List Step → Prop
  | [] =>
    N = 2027025 ∧ r = coreRows ∧ ∀ row ∈ r, 1 < row.2 ∧ row.2 ∣ N
  | s :: tail =>
    StepArithmetic N r s ∧ (∀ row ∈ r, RowArithmetic N s row) ∧
      Eligible (N / s.1) (remainingRows r s) tail

/-- Every successful step check supplies the full stated arithmetic guards. -/
theorem stepGuard_sound (N : Nat) (r : List Row) (s : Step)
    (h : stepGuard N r s = true) :
    StepArithmetic N r s ∧ ∀ row ∈ r, RowArithmetic N s row := by
  have hp := Bool.and_eq_true_iff.mp h
  refine ⟨of_decide_eq_true hp.1, ?_⟩
  intro row hr
  exact of_decide_eq_true (List.all_eq_true.mp hp.2 row hr)

/-- Charged-row guards in the exact form used by the lift uniqueness lemma. -/
theorem charged_row_guards (N : Nat) (r : List Row) (s : Step)
    (h : stepGuard N r s = true) (row : Row) (hr : row ∈ r)
    (hc : containsDigit s row = true) :
    s.1 ∣ row.2 ∧ 0 < row.2 / s.1 ∧ row.2 / s.1 ∣ N / s.1 ∧
      Nat.gcd s.1 ((N / s.1) / (row.2 / s.1)) = 1 := by
  have hrow := (stepGuard_sound N r s h).2 row hr
  have hcase := hrow.2.2
  simpa [hc] using hcase

/-- Every uncharged modulus divides the smaller period. -/
theorem uncharged_row_divides (N : Nat) (r : List Row) (s : Step)
    (h : stepGuard N r s = true) (row : Row) (hr : row ∈ r)
    (hc : containsDigit s row = false) :
    row.2 ∣ N / s.1 := by
  have hrow := (stepGuard_sound N r s h).2 row hr
  have hcase := hrow.2.2
  simpa [hc] using hcase

/-- Checker soundness is proved structurally and does not rely on the
particular finite table. -/
theorem checkArithmetic_sound (N : Nat) (r : List Row) (ss : List Step)
    (h : checkArithmetic N r ss = true) : Eligible N r ss := by
  induction ss generalizing N r with
  | nil =>
    have hp := Bool.and_eq_true_iff.mp h
    have hend : N = 2027025 ∧ r = coreRows := of_decide_eq_true hp.1
    refine ⟨hend.1, hend.2, ?_⟩
    intro row hr
    exact of_decide_eq_true (List.all_eq_true.mp hp.2 row hr)
  | cons s tail ih =>
    have hp := Bool.and_eq_true_iff.mp h
    have hs := stepGuard_sound N r s hp.1
    exact ⟨hs.1, hs.2, ih (N / s.1) (remainingRows r s) hp.2⟩

/-- Check a finite arithmetic segment and its exact output period and rows.
Only the terminal-state test differs from the original complete checker. -/
def checkArithmeticSegment (endN : Nat) (endRows : List Row)
    (N : Nat) (r : List Row) : List Step → Bool
  | [] => decide (N = endN ∧ r = endRows)
  | s :: tail =>
    stepGuard N r s &&
      checkArithmeticSegment endN endRows (N / s.1) (remainingRows r s) tail

/-- A checked arithmetic segment may be prefixed to a checked remainder.
This is a Boolean-checker composition theorem, with no survivor-count or
reverse-peeling iteration assumptions. -/
theorem checkArithmeticSegment_then (xs ys : List Step)
    (N midN : Nat) (r midRows : List Row)
    (hfirst : checkArithmeticSegment midN midRows N r xs = true)
    (hsecond : checkArithmetic midN midRows ys = true) :
    checkArithmetic N r (xs ++ ys) = true := by
  induction xs generalizing N r with
  | nil =>
    have hs : N = midN ∧ r = midRows := of_decide_eq_true hfirst
    have hN := hs.1
    have hr := hs.2
    subst N
    subst r
    exact hsecond
  | cons s tail ih =>
    have hp := Bool.and_eq_true_iff.mp hfirst
    change (stepGuard N r s &&
      checkArithmetic (N / s.1) (remainingRows r s) (tail ++ ys)) = true
    exact Bool.and_eq_true_iff.mpr ⟨hp.1, ih _ _ hp.2⟩

end SunDigitArithmeticDataA62e
