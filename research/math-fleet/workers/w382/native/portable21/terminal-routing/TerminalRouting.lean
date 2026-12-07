import NearSupersets
import RowMixedFront
import TerminalFar

namespace Erdos142Interval90.TerminalRouting
open FourTermInterval FourTermInterval.Extrema
open FourTermInterval.GroupedMask (block block_upper Oracle count_agree)
open FourTermInterval.PositivePhysical (Reaches take known_positive)
open FourTermInterval.PositiveRules (physicalRows physicalTable physicalTable_correct guard all_permitted)
open Erdos142Interval90.PhysicalDecision (Known)
open Erdos142Interval90.PhysicalMaskedDecision (availableWord available_on)
open Erdos142Interval90.MixedFront (mixedBound mixed_bound_sound)
open Erdos142Interval90.WholeRight (Safe)

def held (left near : Nat) := left ||| (near <<< 45)
def near (s : Nat → Bool) := mask s 45 22
def consistent (w : Nat) : Bool := decide (w &&& availableWord w 0 = w)

private theorem coherent {s : Nat → Bool} (free : Free s 90) {w : Nat} (known : Known s w) :
    consistent w = true := by
  apply decide_eq_true
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases h : w.testBit i with
  | false => simp
  | true =>
    obtain ⟨inside,on⟩ := known i h
    simp [available_on free known (by simp : ∀ k, (0:Nat).testBit k = true → s k = false) inside on]

private theorem near_held (s : Nat → Bool) : Known s (near s <<< 45) := by
  intro i bit
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at bit
  obtain ⟨lo,hit⟩ := bit
  have inside : i-45 < 22 := by
    by_contra! far
    have small := TruthColumns.mask_bounded s 45 22
    have off := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right Nat.zero_lt_two far))
    exact Bool.noConfusion (hit.symm.trans off)
  have atBit := mask_testBit s 45 22 (i-45) inside
  rw [show 45+(i-45)=i by omega] at atBit
  exact ⟨by omega,atBit.symm.trans hit⟩

private theorem union_held {s : Nat → Bool} {l n : Nat} (hl : Known s l) (hn : Known s (n <<< 45)) :
    Known s (held l n) := by
  intro i h
  rw [held,Nat.testBit_or,Bool.or_eq_true] at h
  exact h.elim (hl i) (hn i)

private theorem near_count (s : Nat → Bool) : count (near s).testBit 0 22 = count s 45 22 := by
  calc
    count (near s).testBit 0 22 = count (fun j => s (45+j)) 0 22 := by
      apply count_agree
      intro i _ hi
      exact mask_testBit s 45 22 i (by omega)
    _ = count s 45 22 := by simpa only [Nat.add_zero] using count_translate s 45 0 22

def Fallback (last : Nat → Nat → Bool) : Prop := ∀ s l, Free s 90 → Known s l →
  last l (near s) = true → count s 45 45 ≤ 19

def endAccept (cap : Nat → Nat) (last : Nat → Nat → Bool) (l t : Nat) :=
  let w := held l t
  !consistent w || decide (count t.testBit 0 22 + cap (block (availableWord w 0) 67 23) ≤ 19) || last l t

theorem end_sound {cap : Nat → Nat} (oracle : Oracle 23 cap) {last : Nat → Nat → Bool}
    (final : Fallback last) {s : Nat → Bool} (free : Free s 90) {l : Nat} (known : Known s l)
    (ok : endAccept cap last l (near s) = true) : count s 45 45 ≤ 19 := by
  have fixed := union_held known (near_held s)
  simp only [endAccept,coherent free fixed,Bool.not_true,Bool.false_or,Bool.or_eq_true] at ok
  rcases ok with low | rest
  · have small := of_decide_eq_true low
    have far := block_upper (start := 67) (length := 23) (word := availableWord (held l (near s)) 0)
      oracle free (by decide) (by decide) (fun i _ hi on => available_on free fixed (by simp) (by omega) on)
    have same := near_count s
    have total : count s 45 45 = count s 45 22 + count s 67 23 := count_append s 45 22 23
    omega
  · exact final s l free known rest

def seedCheck (cap : Nat → Nat) (last : Nat → Nat → Bool) (l p : Nat) :=
  decide (mixedBound cap l p ≤ 19) ||
    NearSupersets.check p (block (availableWord (held l p) 0) 45 22) (endAccept cap last l)

theorem seed_sound {cap : Nat → Nat} (oracle : Oracle 23 cap) {last : Nat → Nat → Bool}
    (final : Fallback last) {s : Nat → Bool} (free : Free s 90) {l p : Nat} (known : Known s l)
    (found : Reaches s p) (ok : seedCheck cap last l p = true) : count s 45 45 ≤ 19 := by
  rcases Bool.or_eq_true.mp ok with first | rest
  · exact Nat.le_trans (mixed_bound_sound free oracle known found) (of_decide_eq_true first)
  · have fixed := union_held known (known_positive found.1 found.2)
    apply end_sound oracle final free known
    apply NearSupersets.sound (TruthColumns.mask_bounded s 45 22) _ _ rest
    · intro j hj set
      exact (mask_testBit s 45 22 j hj).trans (found.2 j hj set)
    · intro j hj on
      have selected := (mask_testBit s 45 22 j hj).symm.trans on
      simpa only [block,Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and,Nat.testBit_shiftRight]
        using available_on free fixed (by simp : ∀ k, (0:Nat).testBit k = true → s k = false) (by omega : 45+j<90) selected

def leftCheck (cap : Nat → Nat) (last : Nat → Nat → Bool) (l : Nat) :=
  let table := physicalTable l
  Positive22.allPermitted (guard (fun j => table[j]?.getD [])) take (seedCheck cap last l) 0

theorem left_sound {cap : Nat → Nat} (oracle : Oracle 23 cap) {last : Nat → Nat → Bool}
    (final : Fallback last) {l : Nat} (ok : leftCheck cap last l = true)
    (coverage : ∀ s, Free s 90 → 20 ≤ count s 45 45 → ∃ p, Reaches s p) : Safe l := by
  intro s free known
  by_contra! above
  obtain ⟨p,found⟩ := coverage s free (by omega)
  have checked := all_permitted free known physicalRows (fun j => (physicalTable l)[j]?.getD [])
    (physicalTable_correct l) (seedCheck cap last l) ok found.1 found.2
  have bound := seed_sound oracle final free known found checked
  omega

def terminalLookup (rows : List TerminalFar.Context) (left t : Nat) : Bool :=
  rows.any (fun r => decide (r.left = left ∧ r.near = t))

theorem terminal_lookup_sound {rows : List TerminalFar.Context} (bank : TerminalFar.SafeList rows) :
    Fallback (terminalLookup rows) := by
  intro s l free known found
  obtain ⟨r,mem,hit⟩ := List.any_eq_true.mp found
  obtain ⟨hl,hn⟩ := of_decide_eq_true hit
  apply bank r mem s free
  · simpa only [TerminalFar.heldWord,hl,hn,held] using union_held known (near_held s)
  · rw [hn]
    exact (near_count s).ge

#print axioms terminal_lookup_sound
#print axioms left_sound
end Erdos142Interval90.TerminalRouting
