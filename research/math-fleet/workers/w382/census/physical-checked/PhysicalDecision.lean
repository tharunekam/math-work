import CappedSearch
import WindowBound90

namespace Erdos142Interval90.PhysicalDecision
open FourTermInterval FourTermInterval.Capped

/-- Every set bit denotes an actual selected site of the physical interval. -/
def Known (s : Nat → Bool) (word : Nat) := ∀ i, word.testBit i = true → i < 90 ∧ s i = true

/-- The fourth site of a progression can be any of its four positions. -/
def forced (w d : Nat) : Nat :=
  (((w >>> d) &&& (w >>> (2*d))) &&& (w >>> (3*d))) |||
  (((w <<< d) &&& (w >>> d)) &&& (w >>> (2*d))) |||
  (((w <<< (2*d)) &&& (w <<< d)) &&& (w >>> d)) |||
  (((w <<< (3*d)) &&& (w <<< (2*d))) &&& (w <<< d))

theorem forced_clear {s : Nat → Bool} (free : Free s 90) {w : Nat} (known : Known s w)
    (i d : Nat) (inside : i < 90) (pos : 0 < d) (on : s i = true) :
    (forced w d).testBit i = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  have shiftRight (k : Nat) : (w >>> k).testBit i = w.testBit (i+k) := by
    simp only [Nat.testBit_shiftRight,Nat.add_comm]
  simp only [forced,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true,
    shiftRight,Nat.testBit_shiftLeft,decide_eq_true_eq] at hit
  rcases hit with ((a | b) | c) | d'
  · exact free i d pos (known _ a.2).1 on (known _ a.1.1).2 (known _ a.1.2).2 (known _ a.2).2
  · obtain ⟨⟨⟨first,point⟩,third⟩,last⟩ := b
    have eq1 : i-d+d=i := by omega
    have eq2 : i-d+2*d=i+d := by omega
    have eq3 : i-d+3*d=i+2*d := by omega
    apply free (i-d) d pos (by rw [eq3]; exact (known _ last).1) (known _ point).2
    · simpa only [eq1] using on
    · simpa only [eq2] using (known _ third).2
    · simpa only [eq3] using (known _ last).2
  · obtain ⟨⟨⟨first,point⟩,⟨_,second⟩⟩,last⟩ := c
    have eq1 : i-2*d+d=i-d := by omega
    have eq2 : i-2*d+2*d=i := by omega
    have eq3 : i-2*d+3*d=i+d := by omega
    apply free (i-2*d) d pos (by rw [eq3]; exact (known _ last).1) (known _ point).2
    · simpa only [eq1] using (known _ second).2
    · simpa only [eq2] using on
    · simpa only [eq3] using (known _ last).2
  · obtain ⟨⟨⟨first,point⟩,⟨_,second⟩⟩,⟨_,third⟩⟩ := d'
    have eq1 : i-3*d+d=i-2*d := by omega
    have eq2 : i-3*d+2*d=i-d := by omega
    have eq3 : i-3*d+3*d=i := by omega
    apply free (i-3*d) d pos (by rwa [eq3]) (known _ point).2
    · simpa only [eq1] using (known _ second).2
    · simpa only [eq2] using (known _ third).2
    · simpa only [eq3] using on

def forbidden (word : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => forced word (k+1) ||| forbidden word k

theorem forbidden_clear {s : Nat → Bool} (free : Free s 90) {w : Nat} (known : Known s w)
    {i : Nat} (inside : i < 90) (selected : s i = true) (k : Nat) :
    (forbidden w k).testBit i = false := by
  induction k with
  | zero => simp [forbidden]
  | succ k ih => simp only [forbidden,Nat.testBit_or,forced_clear free known i (k+1) inside
      (Nat.zero_lt_succ k) selected,ih,Bool.or_self]

theorem count_mono {s t : Nat → Bool} (a n : Nat)
    (supported : ∀ i, a ≤ i → i < a+n → s i = true → t i = true) :
    count s a n ≤ count t a n := by
  induction n generalizing a with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    have tail := ih (a+1) (fun i lo hi => supported i (by omega) (by omega))
    rw [count,count]
    cases hs : s a with
    | false => cases t a <;> simp <;> omega
    | true =>
      have ht := supported a (Nat.le_refl _) (by omega) hs
      simp only [ht,↓reduceIte]
      omega

def budget (cs : List Nat) (blocked : Nat) (a : Nat) : List Nat → Nat
  | [] => 0
  | n::ns => min (bound cs n) (count (fun i => !blocked.testBit i) a n) + budget cs blocked (a+n) ns

theorem budget_bound {s : Nat → Bool} (free : Free s 90) {cs : List Nat} (caps : CapsValid cs)
    (blocked : Nat) (allowed : ∀ i, i < 90 → s i = true → blocked.testBit i = false)
    (ns : List Nat) (a : Nat) (fits : a+ns.sum ≤ 90) :
    count s a ns.sum ≤ budget cs blocked a ns := by
  induction ns generalizing a with
  | nil => exact Nat.le_refl 0
  | cons n ns ih =>
    simp only [List.sum_cons] at fits ⊢
    rw [count_append,budget]
    apply Nat.add_le_add _ (ih (a+n) (by omega))
    apply Nat.le_min.mpr
    refine ⟨bound_sound caps free a n (by omega),count_mono a n ?_⟩
    intro i _ hi selected
    simp only [allowed i (by omega) selected, Bool.not_false]

inductive Certificate
  | leaf (widths : List Nat)
  | split (site : Nat) (omitted selected : Certificate)

def Certificate.check (cs : List Nat) (target : Nat) (known excluded : Nat) : Certificate → Bool
  | .leaf widths => decide (widths.sum = 45) &&
      decide (budget cs (excluded ||| forbidden known 29) 45 widths ≤ target)
  | .split j no yes => decide (j < 90) &&
      no.check cs target known (excluded ||| 2^j) && yes.check cs target (known ||| 2^j) excluded

theorem Certificate.sound {s : Nat → Bool} (free : Free s 90) {cs : List Nat} (caps : CapsValid cs)
    (cert : Certificate) (target known excluded : Nat) (selected : Known s known)
    (omitted : ∀ i, excluded.testBit i = true → s i = false)
    (checked : cert.check cs target known excluded = true) : count s 45 45 ≤ target := by
  induction cert generalizing known excluded with
  | leaf widths =>
    simp only [Certificate.check,Bool.and_eq_true,decide_eq_true_eq] at checked
    have allowed (i : Nat) (inside : i < 90) (on : s i = true) :
        (excluded ||| forbidden known 29).testBit i = false := by
      have off : excluded.testBit i = false := by
        apply Bool.eq_false_iff.mpr
        intro hit
        exact Bool.noConfusion (on.symm.trans (omitted i hit))
      simp only [Nat.testBit_or,off,forbidden_clear free selected inside on, Bool.or_self]
    have upper := budget_bound free caps _ allowed widths 45 (by rw [checked.1]; decide)
    rw [checked.1] at upper
    exact Nat.le_trans upper checked.2
  | split j no yes noIH yesIH =>
    simp only [Certificate.check,Bool.and_eq_true,decide_eq_true_eq] at checked
    cases hj : s j with
    | false =>
      apply noIH known (excluded ||| 2^j) selected _ checked.1.2
      intro i hit
      rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at hit
      rcases hit with old | eq
      · exact omitted i old
      · subst i; exact hj
    | true =>
      apply yesIH (known ||| 2^j) excluded _ omitted checked.2
      intro i hit
      rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at hit
      rcases hit with old | eq
      · exact selected i old
      · subst i; exact ⟨checked.1.1,hj⟩

end Erdos142Interval90.PhysicalDecision
