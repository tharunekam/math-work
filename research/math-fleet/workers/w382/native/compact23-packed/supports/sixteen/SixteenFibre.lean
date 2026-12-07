import Sparse33Logic

namespace Erdos142Interval90.SixteenFibre
open Erdos142Interval90.SparseMidpoint

def seed : Nat := 31087068186161
def initialOff : List Nat := [1, 2, 3, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 25, 27, 28, 29, 30, 31, 32, 35, 36, 37, 39, 40, 41]
def words : List Nat := [
  52519467446390865881728561,
  278123110574370534726305329,
  278406452563342713439127089,
  433148957474015247801517617,
  510520209929351514982712881,
  549205836157019648573310513,
  1061450373286855804193343025,
  510661880923837604339123761,
  508181457928710323190629937,
  1061453915061717956427253297,
  514326732462449628377777713,
  362004440374247787187406385,
  478061319057252187959199281,
  507075538728003288152147505,
  514329093645691063200384561,
  1096729107245038668115084849,
  514330274237311780611687985,
  514330864533122139317339697,
  550556137823215187751601713,
  1122429553810388584455734833,
  442536874468007512809932337,
  558593753151011913581725233,
  1097031191125989735732348465,
  442682972681071292458731057,
  1130475654640459216679601713,
  1056730736922109067993286193,
  442962034448957618252154417,
  559018913131962019023947313,
  1114908741888100153120261681,
  1091522402977712110876231217,
  1014784242778985555506497073,
  1097031338627884731370833457,
  558021608864764144090875441]

def rightCount (s : Nat → Bool) : Nat := (List.range 45).countP (fun i => s (45+i))
def sameRight (s : Nat → Bool) (w : Nat) : Prop := ∀ i < 45, s (45+i) = w.testBit (45+i)
def valid (w : Nat) : Bool :=
  clean 90 w && (decide (rightCount w.testBit = 15) &&
    (((seed &&& w) == seed) &&
      (List.range 45).all (fun i => w.testBit (45+i) || !clean 90 (w ||| 2^(45+i)))))

set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem checked : words.length = 33 ∧ words.Nodup ∧ words.all valid = true := by decide +kernel

private theorem seed_small {i : Nat} (hit : seed.testBit i = true) : i < 45 := by
  by_contra h
  have small := Nat.lt_of_lt_of_le (by decide +kernel : seed < 2^45)
    (Nat.pow_le_pow_right Nat.zero_lt_two (show 45 ≤ i by omega))
  exact Bool.noConfusion ((Nat.testBit_lt_two_pow small).symm.trans hit)

theorem realizes {w : Nat} (mem : w ∈ words) :
    Free w.testBit 90 ∧ Known w.testBit 90 seed ∧ rightCount w.testBit = 15 := by
  have row := List.all_eq_true.mp checked.2.2 w mem
  obtain ⟨legal, facts⟩ := Bool.and_eq_true.mp row
  obtain ⟨number, rest⟩ := Bool.and_eq_true.mp facts
  have contains : seed &&& w = seed := beq_iff_eq.mp (Bool.and_eq_true.mp rest).1
  refine ⟨free_of_clean legal, ?_, of_decide_eq_true number⟩
  intro i hit
  have bit := congrArg (fun v : Nat => v.testBit i) contains
  change (seed &&& w).testBit i = seed.testBit i at bit
  exact ⟨by have early := seed_small hit; omega, by simpa only [Nat.testBit_and,hit,Bool.true_and] using bit⟩

private theorem agrees {w : Nat} (mem : w ∈ words) {s : Nat → Bool}
    (free : Free s 90) (known : Known s 90 w) : sameRight s w := by
  have row := List.all_eq_true.mp checked.2.2 w mem
  have saturated := (Bool.and_eq_true.mp (Bool.and_eq_true.mp (Bool.and_eq_true.mp row).2).2).2
  intro i hi
  cases bit : w.testBit (45+i) with
  | true => exact (known _ bit).2
  | false =>
    have h := List.all_eq_true.mp saturated i (List.mem_range.mpr hi)
    have bad : clean 90 (w ||| 2^(45+i)) = false := by simpa [bit] using h
    apply Bool.eq_false_iff.mpr
    intro on
    exact Bool.noConfusion (bad.symm.trans (clean_of_known free (extend_known known (by omega) on)))

private theorem count_congr (l : List Nat) (f g : Nat → Bool)
    (agree : ∀ i ∈ l, f i = g i) : l.countP f = l.countP g := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have head := agree i (List.mem_cons_self ..)
    have tail := ih (fun j hj => agree j (List.mem_cons_of_mem _ hj))
    simp only [List.countP_cons,head,tail]

def Covers (on : Nat) (off : List Nat) : Prop :=
  ∀ s : Nat → Bool, Free s 90 → 31 ≤ (List.range 90).countP s →
    Known s 90 on → (∀ i ∈ off, s i = false) → ∃ w ∈ words, Known s 90 w

theorem leaf {on : Nat} {off : List Nat} (cert : Cert)
    (ok : check 90 31 words on off cert = true) : Covers on off := by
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

private def project (s : Nat → Bool) (i : Nat) := if i < 45 then seed.testBit i else s i

theorem classified (cover : Covers seed initialOff) {s : Nat → Bool}
    (free : Free s 90) (known : Known s 90 seed) (large : 15 ≤ rightCount s) :
    ∃ w ∈ words, sameRight s w := by
  have sub (i : Nat) (on : project s i = true) : s i = true := by
    by_cases early : i < 45
    · exact (known i (by simpa only [project,if_pos early] using on)).2
    · simpa only [project,if_neg early] using on
  have legal : Free (project s) 90 := by
    intro a d pos room p q r t
    exact free a d pos room (sub _ p) (sub _ q) (sub _ r) (sub _ t)
  have projKnown : Known (project s) 90 seed := by
    intro i hit
    have early := seed_small hit
    exact ⟨by omega, by simpa only [project,if_pos early] using hit⟩
  have gone : ∀ i ∈ initialOff, project s i = false := by
    have checkedOff : initialOff.all (fun i => decide (i < 45) && !seed.testBit i) = true := by decide +kernel
    intro i hi
    obtain ⟨inside,bit⟩ := Bool.and_eq_true.mp (List.all_eq_true.mp checkedOff i hi)
    have absent : seed.testBit i = false := by simpa using bit
    simpa only [project,if_pos (of_decide_eq_true inside)] using absent
  have right (j : Nat) : project s (45+j) = s (45+j) := by
    simp only [project,if_neg (show ¬ 45+j < 45 by omega)]
  have left : (List.range 45).countP (project s) = 16 := by
    calc
      _ = (List.range 45).countP seed.testBit := count_congr _ _ _ (fun i hi => by
        simp only [project,if_pos (List.mem_range.mp hi)])
      _ = 16 := by decide +kernel
  have sameRightFn : (fun j => project s (45+j)) = (fun j => s (45+j)) := funext right
  have total : (List.range 90).countP (project s) = 16 + rightCount s := by
    simpa only [left,sameRightFn,rightCount] using count_split (project s) 45 45
  obtain ⟨w,mem,found⟩ := cover (project s) legal (by omega) projKnown gone
  exact ⟨w,mem,agrees mem free (fun i hi => ⟨(found i hi).1,sub i (found i hi).2⟩)⟩

theorem upper (cover : Covers seed initialOff) {s : Nat → Bool}
    (free : Free s 90) (known : Known s 90 seed) : rightCount s ≤ 15 := by
  by_contra h
  obtain ⟨w,mem,agree⟩ := classified cover free known (by omega)
  have exactCount := (realizes mem).2.2
  have same : rightCount s = rightCount w.testBit :=
    count_congr _ _ _ (fun i hi => agree i (List.mem_range.mp hi))
  omega

theorem equality_iff (cover : Covers seed initialOff) {s : Nat → Bool}
    (free : Free s 90) (known : Known s 90 seed) :
    rightCount s = 15 ↔ ∃ w ∈ words, sameRight s w := by
  constructor
  · intro eq
    exact classified cover free known (by omega)
  · rintro ⟨w,mem,agree⟩
    have same : rightCount s = rightCount w.testBit :=
      count_congr _ _ _ (fun i hi => agree i (List.mem_range.mp hi))
    exact same.trans (realizes mem).2.2

theorem different_right_masks : (words.map (fun w => w >>> 45)).Nodup := by decide +kernel

end Erdos142Interval90.SixteenFibre
