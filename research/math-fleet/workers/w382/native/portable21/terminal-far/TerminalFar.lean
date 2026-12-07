import PhysicalMaskedDecision

namespace Erdos142Interval90.TerminalFar
open FourTermInterval FourTermInterval.Extrema FourTermInterval.GroupedMask
open FourTermInterval.AvailabilityCatalogue Erdos142Interval90.PhysicalDecision
open Erdos142Interval90.PhysicalMaskedDecision (availableWord available_on)

def check (target w off : Nat) : Certificate → Bool
  | .leaf parts => decide (parts.sum = 23) && parts.all (fun n => decide (n ≤ 20)) &&
      decide (cost FourTermInterval.MaskCapacity.Table20.cap (availableWord w off) 67 parts ≤ target)
  | .split j no yes => decide (j < 90) && check target w (off ||| 2^j) no &&
      check target (w ||| 2^j) off yes

theorem sound {s : Nat → Bool} (free : Free s 90) (cert : Certificate) (target w off : Nat)
    (known : Known s w) (absent : ∀ i, off.testBit i = true → s i = false)
    (ok : check target w off cert = true) : count s 67 23 ≤ target := by
  induction cert generalizing w off with
  | leaf parts =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    have small (n : Nat) (mem : n ∈ parts) : n ≤ 20 :=
      of_decide_eq_true (List.all_eq_true.mp ok.1.2 n mem)
    have bound := partition_upper (word := availableWord w off)
      FourTermInterval.MaskCapacity.Table20.upper free parts 67 small (by omega)
      (fun i _ hi on => available_on free known absent (by omega) on)
    rw [ok.1.1] at bound
    exact Nat.le_trans bound ok.2
  | split j no yes ih0 ih1 =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    cases h : s j with
    | false =>
      apply ih0 w (off ||| 2^j) known _ ok.1.2
      intro i present
      rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at present
      rcases present with old | e
      · exact absent i old
      · subst i; exact h
    | true =>
      apply ih1 (w ||| 2^j) off _ absent ok.2
      intro i present
      rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at present
      rcases present with old | e
      · exact known i old
      · subst i; exact ⟨ok.1.1,h⟩

structure Context where
  left : Nat
  near : Nat
  need : Nat
  deriving DecidableEq

def heldWord (r : Context) : Nat := r.left ||| (r.near <<< 45)

def Safe (r : Context) : Prop := ∀ s : Nat → Bool, Free s 90 → Known s (heldWord r) →
  count s 45 22 ≤ count r.near.testBit 0 22 → count s 45 45 ≤ 19

private theorem split_count (s : Nat → Bool) (a n m : Nat) :
    count s a (n+m) = count s a n + count s (a+n) m := by
  induction n generalizing a with
  | zero => simp [count]
  | succ n ih =>
    have finish : a+1+n = a+(n+1) := by omega
    cases bit : s a <;> simp [Nat.succ_add,count,bit,ih,finish,Nat.add_assoc] <;> omega

def accepts (r : Context) (tree : Certificate) : Bool :=
  decide (0 < r.need ∧ count r.near.testBit 0 22 + r.need = 20) &&
    check (r.need-1) (heldWord r) 0 tree

theorem accepts_sound {r : Context} {tree : Certificate} (ok : accepts r tree = true) : Safe r := by
  intro s free held near
  have both := Bool.and_eq_true_iff.mp ok
  obtain ⟨pos,equation⟩ := of_decide_eq_true both.1
  have far := sound free tree (r.need-1) (heldWord r) 0 held (by simp) both.2
  have sum := split_count s 45 22 23
  change count s 45 45 = count s 45 22 + count s 67 23 at sum
  omega

def Good (rows : List (Context × Certificate)) : Prop := ∀ e ∈ rows, Safe e.1

theorem good_of_all {rows : List (Context × Certificate)}
    (ok : rows.all (fun e => accepts e.1 e.2) = true) : Good rows := by
  intro e mem
  exact accepts_sound (List.all_eq_true.mp ok e mem)

def SafeList (cases : List Context) : Prop := ∀ r ∈ cases, Safe r

theorem safe_cases {rows : List (Context × Certificate)} (good : Good rows) : SafeList (rows.map Prod.fst) := by
  intro r mem
  obtain ⟨e,inside,rfl⟩ := List.mem_map.mp mem
  exact good e inside

theorem append_safe {a b : List Context} (ha : SafeList a) (hb : SafeList b) : SafeList (a++b) := by
  intro r mem
  rcases List.mem_append.mp mem with left | right
  · exact ha r left
  · exact hb r right

#print axioms accepts_sound
end Erdos142Interval90.TerminalFar
