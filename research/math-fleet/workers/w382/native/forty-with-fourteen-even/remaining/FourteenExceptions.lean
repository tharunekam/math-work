import WholeMask
import InitialEven14

namespace Erdos142Interval90.FourteenPrefixes
open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.WholeMask Erdos142Interval90.PhysicalDecision
open Erdos142Interval90.PhysicalMaskedDecision

def StaysInside (s : Nat → Bool) (winner : Nat) :=
  ∀ i, i < 90 → s i = true → winner.testBit i = true

def Except (target winner on off : Nat) : Prop := ∀ s : Nat → Bool, Free s 90 →
  Known s on → (∀ i, off.testBit i = true → s i = false) →
  count s 0 90 ≤ target ∨ StaysInside s winner

theorem from_bound {target winner on off : Nat} (h : Claim target on off) :
    Except target winner on off := fun s free known missing => Or.inl (h s free known missing)

theorem fork_except {target winner on off j : Nat} (inside : j < 90)
    (no : Except target winner on (off ||| 2^j)) (yes : Except target winner (on ||| 2^j) off) :
    Except target winner on off := by
  intro s free held absent
  cases pick : s j with
  | false =>
    apply no s free held
    intro i h
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
    rcases h with earlier | same
    · exact absent i earlier
    · subst i
      exact pick
  | true =>
    apply yes s free _ absent
    intro i h
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
    rcases h with earlier | same
    · exact held i earlier
    · subst i
      exact ⟨inside, pick⟩

inductive Tree
  | bounded (widths : List Nat)
  | contained
  | split (site : Nat) (no yes : Tree)

def evaluate (target winner on off : Nat) : Tree → Bool
  | .bounded parts => WholeMask.check target on off (.leaf parts)
  | .contained => decide ((availableWord on off &&& winner) = availableWord on off)
  | .split j no yes => decide (j < 90) &&
      evaluate target winner on (off ||| 2^j) no && evaluate target winner (on ||| 2^j) off yes

theorem accepts (tree : Tree) (target winner on off : Nat)
    (ok : evaluate target winner on off tree = true) : Except target winner on off := by
  induction tree generalizing on off with
  | bounded parts =>
    exact from_bound (WholeMask.checked (.leaf parts) target on off ok)
  | contained =>
    have same : (availableWord on off &&& winner) = availableWord on off := of_decide_eq_true ok
    intro s free known missing
    right
    intro i inside selected
    have av := available_on free known missing inside selected
    have bits := congrArg (fun v : Nat => v.testBit i) same
    simpa only [Nat.testBit_and, av, Bool.true_and] using bits
  | split j no yes noIH yesIH =>
    simp only [evaluate, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact fork_except ok.1.1 (noIH _ _ ok.1.2) (yesIH _ _ ok.2)

def winner : Nat := 1146621549512987051826419431

theorem attained : Free winner.testBit 90 ∧ count (evens winner.testBit) 0 23 = 14 ∧
    count winner.testBit 0 90 = 40 := by
  exact ⟨PackedFree.sound 90 winner (by decide +kernel), by decide +kernel, by decide +kernel⟩

theorem count_subset {s t : Nat → Bool} (a n : Nat)
    (sub : ∀ i, a ≤ i → i < a+n → s i = true → t i = true) :
    count s a n ≤ count t a n := by
  induction n generalizing a with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have tail := ih (a+1) (fun i lo hi chosen => sub i (by omega) (by omega) chosen)
    have h := sub a (by omega) (by omega)
    cases x : s a <;> cases y : t a <;> simp [count,x,y] at h ⊢ <;> omega

private theorem equal_masks {s t : Nat → Bool} (a n : Nat)
    (sub : ∀ i, a ≤ i → i < a+n → s i = true → t i = true)
    (eq : count s a n = count t a n) : mask s a n = mask t a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have rest (i : Nat) (lo : a+1 ≤ i) (hi : i < a+1+n) (on : s i = true) : t i = true :=
      sub i (by omega) (by omega) on
    have bound := count_subset (s := s) (t := t) (a+1) n rest
    cases x : s a <;> cases y : t a
    · simp [count,x,y] at eq
      simp [mask,x,y,ih (a+1) rest eq]
    · simp [count,x,y] at eq
      omega
    · have yes := sub a (Nat.le_refl _) (by omega) x
      simp [y] at yes
    · simp [count,x,y] at eq
      simp [mask,x,y,ih (a+1) rest eq]

theorem identify {s : Nat → Bool} (sub : StaysInside s winner) (large : 40 ≤ count s 0 90) :
    mask s 0 90 = winner := by
  have subrange (i : Nat) (_lo : 0 ≤ i) (hi : i < 0+90) (on : s i = true) :
      winner.testBit i = true := sub i (by omega) on
  have bound := count_subset (s := s) (t := winner.testBit) 0 90 subrange
  have size := attained.2.2
  have result := equal_masks 0 90 subrange (by omega)
  exact result.trans (by decide +kernel : mask winner.testBit 0 90 = winner)

end Erdos142Interval90.FourteenPrefixes
