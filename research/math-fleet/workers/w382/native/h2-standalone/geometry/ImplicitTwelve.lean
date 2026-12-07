import DirectTwelve
import PhysicalDecision
import AvailabilityCatalogue
import ForwardCap44

namespace Erdos142Interval90.ImplicitTwelve
open FourTermInterval FourTermInterval.Capped FourTermInterval.GroupedMask
open FourTermInterval.AvailabilityCatalogue Erdos142Interval90.PhysicalDecision

def Supports (s : Nat → Bool) (word : Nat) : Prop :=
  ∀ i, i < 90 → s i = true → word.testBit i = true

def permitted (on : Nat) : Nat := available 90 (forbidden on 29)

theorem supported {s : Nat → Bool} (free : Free s 90) {on : Nat} (held : Known s on) :
    Supports s (permitted on) := by
  intro i inside selected
  have clear := forbidden_clear free held inside selected 29
  simp [permitted,available,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
    Nat.testBit_mod_two_pow,inside,clear]

def layout (width : Nat) (ns : List Nat) : Bool :=
  decide (ns.sum = width) && ns.all (fun n => decide (n ≤ 12))

def score (board start uniform : Nat) : List (List Nat) → Nat
  | [] => uniform
  | ns :: more => min (cost DirectTwelve.cap board start ns) (score board start uniform more)

private theorem score_upper {s : Nat → Bool} {board : Nat}
    (free : Free s 90) (support : Supports s board) (start width uniform : Nat)
    (fits : start+width ≤ 90) (baseline : count s start width ≤ uniform)
    (layouts : List (List Nat)) (valid : layouts.all (layout width) = true) :
    count s start width ≤ score board start uniform layouts := by
  induction layouts with
  | nil => exact baseline
  | cons ns more ih =>
    simp only [List.all_cons, Bool.and_eq_true] at valid
    have shape := valid.1
    simp only [layout, Bool.and_eq_true, decide_eq_true_eq] at shape
    have small (n : Nat) (h : n ∈ ns) : n ≤ 12 :=
      of_decide_eq_true (List.all_eq_true.mp shape.2 n h)
    have top := partition_upper (word := board) DirectTwelve.upper free ns start small
      (by rw [shape.1]; exact fits) (fun i _ hi selected => support i (by omega) selected)
    rw [shape.1] at top
    exact Nat.le_min.mpr ⟨top,ih valid.2⟩

def near : List (List Nat) := [[11,11],[12,10],[10,12],[5,12,5]]
def far : List (List Nat) := [[11,12],[12,11],[5,12,6],[6,12,5],[8,8,7]]

def packs (board : Nat) : Bool := decide (score board 45 13 near + score board 67 14 far ≤ 18)

private theorem packed {s : Nat → Bool} {board : Nat} (free : Free s 90)
    (support : Supports s board) (ok : packs board = true) : count s 45 45 ≤ 18 := by
  have left := score_upper free support 45 22 13 (by decide)
    (bound_sound ForwardCap44.all free 45 22 (by decide)) near (by decide)
  have right := score_upper free support 67 23 14 (by decide)
    (bound_sound ForwardCap44.all free 67 23 (by decide)) far (by decide)
  have joined := count_append s 45 22 23
  change count s 45 45 = count s 45 22 + count s 67 23 at joined
  have limit : score board 45 13 near + score board 67 14 far ≤ 18 := of_decide_eq_true ok
  omega

def pivot (on board : Nat) : Nat :=
  let unknown := ((board ^^^ (board &&& on)) >>> 45) % 2^45
  if unknown = 0 then 90 else 45 + Nat.log2 (unknown ^^^ (unknown &&& (unknown-1)))

def check : Nat → Nat → Nat → Bool
  | 0, _, board => packs board
  | k+1, on, board =>
    let j := pivot on board
    let insert := on ||| 2^j
    packs board || (decide (j < 90) &&
      check k on (board ^^^ 2^j) &&
      check k insert (board &&& permitted insert))

theorem checked {s : Nat → Bool} (free : Free s 90) (fuel on board : Nat)
    (held : Known s on) (support : Supports s board) (ok : check fuel on board = true) :
    count s 45 45 ≤ 18 := by
  induction fuel generalizing on board with
  | zero => exact packed free support ok
  | succ k ih =>
    let j := pivot on board
    change (packs board || (decide (j < 90) && check k on (board ^^^ 2^j) &&
      check k (on ||| 2^j) (board &&& permitted (on ||| 2^j)))) = true at ok
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
    rcases ok with done | ⟨⟨inside,no⟩,yes⟩
    · exact packed free support done
    · cases h : s j with
      | false =>
        apply ih on (board ^^^ 2^j) held _ no
        intro i bound present
        have different : j ≠ i := by
          intro same
          subst i
          exact Bool.noConfusion (present.symm.trans h)
        rw [Nat.testBit_xor, Nat.testBit_two_pow_of_ne different, support i bound present]
        decide
      | true =>
        have more : Known s (on ||| 2^j) := by
          intro i member
          rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at member
          rcases member with old | same
          · exact held i old
          · subst i
            exact ⟨inside,h⟩
        apply ih (on ||| 2^j) (board &&& permitted (on ||| 2^j)) more _ yes
        intro i bound present
        rw [Nat.testBit_and, support i bound present, supported free more i bound present]
        decide

def good (word : Nat) : Bool := check 45 word (permitted word)

theorem from_list {words : List Nat} (ok : words.all good = true)
    {word : Nat} (mem : word ∈ words) {s : Nat → Bool} (free : Free s 90) (held : Known s word) :
    count s 45 45 ≤ 18 :=
  checked free 45 word (permitted word) held (supported free held) (List.all_eq_true.mp ok word mem)

end Erdos142Interval90.ImplicitTwelve
