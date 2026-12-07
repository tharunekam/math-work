import PhysicalMaskedDecision
import ForwardCap44

namespace Erdos142Interval90.DirectRight
open FourTermInterval FourTermInterval.Capped FourTermInterval.GroupedMask
open Erdos142Interval90.PhysicalDecision Erdos142Interval90.PhysicalMaskedDecision

/-- A block is bounded either by its original unmasked capacity or by masked subintervals. -/
abbrev Block := Option (List Nat)

def valid (width : Nat) : Block → Bool
  | none => true
  | some parts => decide (parts.sum = width) && parts.all (fun n => decide (n ≤ 20))

def blockCost (word start uniform : Nat) : Block → Nat
  | none => uniform
  | some parts => cost FourTermInterval.MaskCapacity.Table20.cap word start parts

private theorem block_upper {s : Nat → Bool} {on off : Nat} (free : Free s 90)
    (known : Known s on) (absent : ∀ i, off.testBit i = true → s i = false)
    (start width uniform : Nat) (fits : start+width ≤ 90) (normal : count s start width ≤ uniform)
    (parts : Block) (shape : valid width parts = true) :
    count s start width ≤ blockCost (availableWord on off) start uniform parts := by
  cases parts with
  | none => exact normal
  | some ns =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at shape
    have small (n : Nat) (member : n ∈ ns) : n ≤ 20 :=
      of_decide_eq_true (List.all_eq_true.mp shape.2 n member)
    have bound := partition_upper (word := availableWord on off)
      FourTermInterval.MaskCapacity.Table20.upper free ns start small (by rw [shape.1]; exact fits)
      (fun i _ hi selected => available_on free known absent (by omega) selected)
    simpa only [blockCost, shape.1] using bound

inductive Tree
  | pack (near far : Block)
  | split (site : Nat) (omitted selected : Tree)
  | clash (start step : Nat)

def check (target on off : Nat) : Tree → Bool
  | .pack near far =>
    let available := availableWord on off
    valid 22 near && valid 23 far &&
      decide (blockCost available 45 13 near + blockCost available 67 14 far ≤ target)
  | .split j x y => decide (j < 90) &&
      check target on (off ||| 2^j) x && check target (on ||| 2^j) off y
  | .clash a d => decide (0 < d ∧ a+3*d < 90 ∧ on.testBit a = true ∧
      on.testBit (a+d) = true ∧ on.testBit (a+2*d) = true ∧ on.testBit (a+3*d) = true)

theorem sound {s : Nat → Bool} (free : Free s 90) (tree : Tree) (target on off : Nat)
    (known : Known s on) (absent : ∀ i, off.testBit i = true → s i = false)
    (ok : check target on off tree = true) : count s 45 45 ≤ target := by
  induction tree generalizing on off with
  | pack near far =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    have n := block_upper free known absent 45 22 13 (by decide)
      (bound_sound ForwardCap44.all free 45 22 (by decide)) near ok.1.1
    have f := block_upper free known absent 67 23 14 (by decide)
      (bound_sound ForwardCap44.all free 67 23 (by decide)) far ok.1.2
    have joined := count_append s 45 22 23
    change count s 45 45 = count s 45 22 + count s 67 23 at joined
    omega
  | split j x y hx hy =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    cases h : s j with
    | false =>
      apply hx on (off ||| 2^j) known _ ok.1.2
      intro i bit
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at bit
      rcases bit with old | eq
      · exact absent i old
      · subst i
        exact h
    | true =>
      apply hy (on ||| 2^j) off _ absent ok.2
      intro i bit
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at bit
      rcases bit with old | eq
      · exact known i old
      · subst i
        exact ⟨ok.1.1,h⟩
  | clash a d =>
    simp only [check, decide_eq_true_eq] at ok
    obtain ⟨pos,inside,first,second,third,last⟩ := ok
    exact False.elim (free a d pos inside (known _ first).2 (known _ second).2
      (known _ third).2 (known _ last).2)

def ValidFor (word : Nat) (tree : Tree) : Bool := check 18 word 0 tree

theorem from_valid {s : Nat → Bool} {word : Nat} (free : Free s 90) (known : Known s word)
    (tree : Tree) (accepted : ValidFor word tree = true) : count s 45 45 ≤ 18 :=
  sound free tree 18 word 0 known (by intro i h; simp at h) accepted

#print axioms sound
end Erdos142Interval90.DirectRight
