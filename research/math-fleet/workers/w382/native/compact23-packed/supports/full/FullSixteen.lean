import Sparse33Logic

namespace Erdos142Interval90.SixteenFull
open Erdos142Interval90.SparseMidpoint

def seed : Nat := 31087068186161
def words : List Nat := [52519467446391072175425339,
  362004440374247993481103163,
  442962034448957824545851195,
  442962034448957824545853043,
  478061319057252394252896059,
  507075538728003494445844283,
  514326732462449834671474491,
  514329093645691269494081339,
  514330274237311986905384763,
  514330864533122345611036475,
  558021608864764350384572215,
  558021608864764350384572219,
  559018913131962225317644091,
  559018913131962225317645939]
def total (s : Nat → Bool) := (List.range 90).countP s
def left (s : Nat → Bool) := (List.range 45).countP s
def right (s : Nat → Bool) := (List.range 45).countP (fun i => s (45+i))
def sameBoard (s : Nat → Bool) (w : Nat) : Prop := ∀ i < 90, s i = w.testBit i
def valid (w : Nat) : Bool :=
  clean 90 w && (decide (total w.testBit = 38 ∧ left w.testBit = 23 ∧ right w.testBit = 15) &&
    (((seed &&& w) == seed) &&
      (List.range 90).all (fun i => w.testBit i || !clean 90 (w ||| 2^i))))

set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem inventory : words.length = 14 ∧ words.Nodup ∧ words.all valid = true := by decide +kernel

theorem realizes {w : Nat} (mem : w ∈ words) :
    Free w.testBit 90 ∧ Known w.testBit 90 seed ∧
    total w.testBit = 38 ∧ left w.testBit = 23 ∧ right w.testBit = 15 := by
  have row := List.all_eq_true.mp inventory.2.2 w mem
  obtain ⟨legal, facts⟩ := Bool.and_eq_true.mp row
  obtain ⟨sizes,rest⟩ := Bool.and_eq_true.mp facts
  have equation : seed &&& w = seed := beq_iff_eq.mp (Bool.and_eq_true.mp rest).1
  refine ⟨free_of_clean legal, ?_, of_decide_eq_true sizes⟩
  intro i hit
  have inRange : i < 90 := by
    by_contra h
    have small := Nat.lt_of_lt_of_le (by decide +kernel : seed < 2^90)
      (Nat.pow_le_pow_right Nat.zero_lt_two (show 90 ≤ i by omega))
    exact Bool.noConfusion ((Nat.testBit_lt_two_pow small).symm.trans hit)
  have eq := congrArg (fun n : Nat => n.testBit i) equation
  change (seed &&& w).testBit i = seed.testBit i at eq
  exact ⟨inRange,by simpa only [Nat.testBit_and,hit,Bool.true_and] using eq⟩

theorem agrees {w : Nat} (mem : w ∈ words) {s : Nat → Bool}
    (free : Free s 90) (known : Known s 90 w) : sameBoard s w := by
  have row := List.all_eq_true.mp inventory.2.2 w mem
  have saturated := (Bool.and_eq_true.mp (Bool.and_eq_true.mp (Bool.and_eq_true.mp row).2).2).2
  intro i hi
  cases bit : w.testBit i with
  | true => exact (known i bit).2
  | false =>
    have h := List.all_eq_true.mp saturated i (List.mem_range.mpr hi)
    have bad : clean 90 (w ||| 2^i) = false := by simpa [bit] using h
    apply Bool.eq_false_iff.mpr
    intro on
    exact Bool.noConfusion (bad.symm.trans (clean_of_known free (extend_known known hi on)))

private theorem count_congr (l : List Nat) (f g : Nat → Bool)
    (agree : ∀ i ∈ l, f i = g i) : l.countP f = l.countP g := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have head := agree i (List.mem_cons_self ..)
    have tail := ih (fun j hj => agree j (List.mem_cons_of_mem _ hj))
    simp only [List.countP_cons,head,tail]

def Covers (on : Nat) (off : List Nat) : Prop :=
  ∀ s : Nat → Bool, Free s 90 → 38 ≤ total s →
    Known s 90 on → (∀ i ∈ off, s i = false) → ∃ w ∈ words, Known s 90 w

theorem leaf {on : Nat} {off : List Nat} (cert : Cert)
    (ok : check 90 38 words on off cert = true) : Covers on off := by
  intro s free enough known gone
  exact cover_of_check free (by decide) enough cert on off known gone ok

theorem fork {on j : Nat} {off : List Nat} (fits : j < 90)
    (no : Covers on (j::off)) (yes : Covers (on ||| 2^j) off) : Covers on off := by
  intro s free enough known gone
  cases bit : s j with
  | false =>
    apply no s free enough known
    intro i hi
    rcases List.mem_cons.mp hi with eq | old
    · simpa only [eq] using bit
    · exact gone i old
  | true => exact yes s free enough (extend_known known fits bit) gone

theorem extremal (cover : Covers seed []) {s : Nat → Bool} (free : Free s 90)
    (known : Known s 90 seed) (atLeast : 38 ≤ total s) :
    ∃ w ∈ words, sameBoard s w := by
  obtain ⟨w,mem,selected⟩ := cover s free atLeast known (by simp)
  exact ⟨w,mem,agrees mem free selected⟩

theorem sizes_of_match {s : Nat → Bool} {w : Nat} (mem : w ∈ words) (equal : sameBoard s w) :
    total s = 38 ∧ left s = 23 ∧ right s = 15 := by
  have sizes := (realizes mem).2.2
  have all : total s = total w.testBit := count_congr _ _ _ (fun i hi => equal i (List.mem_range.mp hi))
  have l : left s = left w.testBit :=
    count_congr _ _ _ (fun i hi => equal i (by have bound := List.mem_range.mp hi; omega))
  have r : right s = right w.testBit :=
    count_congr _ _ _ (fun i hi => equal (45+i) (by have bound := List.mem_range.mp hi; omega))
  exact ⟨all.trans sizes.1,l.trans sizes.2.1,r.trans sizes.2.2⟩

theorem upper (cover : Covers seed []) {s : Nat → Bool} (free : Free s 90)
    (known : Known s 90 seed) : total s ≤ 38 := by
  by_contra h
  obtain ⟨w,mem,eq⟩ := extremal cover free known (by omega)
  have size := (sizes_of_match mem eq).1
  omega

theorem classify (cover : Covers seed []) {s : Nat → Bool} (free : Free s 90)
    (known : Known s 90 seed) : total s = 38 ↔ ∃ w ∈ words, sameBoard s w := by
  constructor
  · intro size
    exact extremal cover free known (by omega)
  · rintro ⟨w,mem,equal⟩
    exact (sizes_of_match mem equal).1

end Erdos142Interval90.SixteenFull
