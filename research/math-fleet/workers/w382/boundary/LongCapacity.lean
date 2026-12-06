import AvailabilityCatalogue
import PackedFree

namespace Erdos142Interval90.LongCapacity
open FourTermInterval FourTermInterval.Extrema FourTermInterval.Capped
open FourTermInterval.GroupedMask FourTermInterval.AvailabilityCatalogue

/-- A long tile uses the interval bound. A short tile retains its individual
occupied positions when consulting the verified twenty-site table. -/
def tariff (small : Nat → Nat) (caps : List Nat) (word start length : Nat) : Nat :=
  if length ≤ 20 then small (block word start length) else bound caps length

def total (small : Nat → Nat) (caps : List Nat) (word : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | start, n :: ns => tariff small caps word start n + total small caps word (start+n) ns

theorem tile_sum {small : Nat → Nat} {caps : List Nat} (oracle : Oracle 20 small)
    (known : CapsValid caps) {s : Nat → Bool} {board word : Nat} (free : Free s board)
    (parts : List Nat) (start : Nat) (room : start+parts.sum ≤ board)
    (support : ∀ i < board, s i = true → word.testBit i = true) :
    count s start parts.sum ≤ total small caps word start parts := by
  induction parts generalizing start with
  | nil => exact Nat.le_refl 0
  | cons n ns ih =>
    have fits : start+n+ns.sum ≤ board := by simpa only [List.sum_cons,Nat.add_assoc] using room
    have first : count s start n ≤ tariff small caps word start n := by
      unfold tariff
      split
      · exact block_upper (width := 20) (word := word) oracle free (by omega)
          (by assumption) (fun i _ hi on => support i (by omega) on)
      · exact bound_sound known free start n (by omega)
    have rest := ih (start+n) fits
    simpa only [List.sum_cons,count_append,total] using Nat.add_le_add first rest

theorem from_tiles {small : Nat → Nat} {caps : List Nat} (oracle : Oracle 20 small)
    (known : CapsValid caps) {word k : Nat} (parts : List Nat) (covers : parts.sum = 45)
    (price : total small caps word 0 parts ≤ k) : Local 45 word k := by
  intro s free supported
  have sum := tile_sum oracle known (word := word) free parts 0 (by omega) supported
  rw [covers] at sum
  exact Nat.le_trans sum price

theorem relax {word a b : Nat} (h : Local 45 word a) (le : a ≤ b) : Local 45 word b :=
  fun s free supported => Nat.le_trans (h s free supported) le

structure Envelope where
  value : Nat → Nat
  valid : ∀ w, Local 45 w (value w)

def Envelope.insert (w k : Nat) (h : Local 45 w k) (below above : Envelope) : Envelope where
  value := fun x => if x = w then k else if x < w then below.value x else above.value x
  valid := by
    intro x
    split
    · rename_i equality
      subst x
      exact h
    · split
      · exact below.valid x
      · exact above.valid x

def weight (table : Envelope) (start length banned : Nat) : Nat :=
  table.value (block (available 45 banned) start length)

theorem weight_valid (table : Envelope) : ValidScore 45 (weight table) := by
  intro s free start length banned room absent
  exact block_of_local (width := 45) (word := available 45 banned) (start := start)
    (length := length) (table.valid _) free room (by omega)
    (fun i _ hi on => permitted (by omega) absent on)

def Attained (word k : Nat) : Prop := ∃ s : Nat → Bool, Free s 45 ∧
  (∀ i < 45, s i = true → word.testBit i = true) ∧ count s 0 45 = k

theorem attained {word k w : Nat} (legal : PackedFree.check 45 w = true)
    (inside : w &&& word = w) (size : count w.testBit 0 45 = k) : Attained word k := by
  refine ⟨w.testBit, PackedFree.sound 45 w legal, ?_, size⟩
  intro i _ on
  have eq := congrArg (fun x : Nat => x.testBit i) inside
  simpa only [Nat.testBit_and,on,Bool.true_and] using eq

end Erdos142Interval90.LongCapacity
