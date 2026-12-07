import ScoreLookup

namespace Erdos142Interval90.PlanePacking
open FourTermInterval FourTermInterval.Capped FourTermInterval.GroupedMask
open Erdos142Interval90.TruthColumns Erdos142Interval90.WindowPlanes Erdos142Interval90.ScoreLookup
open Erdos142Interval90.ImplicitTwelve

def domain (width : Nat) := 2^(2^width)-1

def constant (width cap bit : Nat) := if cap.testBit bit then domain width else 0

theorem constant_value (width cap w : Nat) (bounded : cap < 16) (inside : w < 2^width) :
    value w (four (constant width cap)) = cap := by
  apply four_value w cap _ bounded
  intro b _
  cases h : cap.testBit b <;> simp [constant,h,domain,Nat.testBit_two_pow_sub_one,inside]

def costs (width start : Nat) : List Nat → List Nat
  | [] => []
  | len :: tail => plus (four (localPlane width start len)) (costs width (start+len) tail)

theorem costs_value (width w : Nat) (inside : w < 2^width) (ns : List Nat) (start : Nat)
    (fits : start+ns.sum ≤ width) :
    value w (costs width start ns) = cost DirectTwelve.cap w start ns := by
  induction ns generalizing start with
  | nil => rfl
  | cons len tail ih =>
    simp only [List.sum_cons] at fits
    rw [costs,plus_value,local_value _ _ _ _ (by omega) inside,ih _ (by omega)] <;> rfl

def choices (width : Nat) (target : List Nat) (base : Nat) : List (List Nat) → Nat
  | [] => base
  | ns :: rs => leBits (costs width 0 ns) target (domain width) ||| choices width target base rs

def cover (width family uniform : Nat) (rows : List (List Nat)) : Nat :=
  let target := four (outputPlane width family)
  let base := leBits (four (constant width uniform)) target (domain width)
  choices width target base rows

theorem choice_sound {s : Nat → Bool} (width family uniform w : Nat)
    (wide : 11 ≤ width) (short : uniform < 16) (inside : w < 2^width)
    (free : Free s width) (support : ∀ i, i < width → s i = true → w.testBit i = true)
    (baseline : count s 0 width ≤ uniform) (rows : List (List Nat))
    (valid : rows.all (layout width) = true) (hit : (cover width family uniform rows).testBit w = true) :
    count s 0 width ≤ ScoreLookup.score w family := by
  have active : (domain width).testBit w = true := by simp [domain,Nat.testBit_two_pow_sub_one,inside]
  have target := result_value width family w wide inside
  unfold cover at hit
  induction rows with
  | nil =>
    have upper := (leBits_at w (four (constant width uniform)) (four (outputPlane width family))
      (domain width)).mp hit
    rw [constant_value _ _ _ short inside,target,active] at upper
    simp only [if_true,Nat.add_zero] at upper
    exact Nat.le_trans baseline upper
  | cons ns more ih =>
    simp only [choices,Nat.testBit_or,Bool.or_eq_true] at hit
    simp only [List.all_cons,Bool.and_eq_true] at valid
    rcases hit with close | rest
    · have shape := valid.1
      simp only [layout,Bool.and_eq_true,decide_eq_true_eq] at shape
      have small (q : Nat) (mem : q ∈ ns) : q ≤ 12 :=
        of_decide_eq_true (List.all_eq_true.mp shape.2 q mem)
      have physical := partition_upper (word:=w) DirectTwelve.upper free ns 0 small
        (by rw [shape.1]; omega) (fun i _ hi selected => support i (by omega) selected)
      rw [shape.1] at physical
      have upper := (leBits_at w (costs width 0 ns) (four (outputPlane width family))
        (domain width)).mp close
      rw [costs_value _ _ inside _ 0 (by omega),target,active] at upper
      simp only [if_true,Nat.add_zero] at upper
      exact Nat.le_trans physical upper
    · exact ih valid.2 rest

theorem local_bound {s : Nat → Bool} (width family uniform w : Nat)
    (wide : 11 ≤ width) (short : uniform < 16) (inside : w < 2^width)
    (free : Free s width) (support : ∀ i, i < width → s i = true → w.testBit i = true)
    (baseline : count s 0 width ≤ uniform) (rows : List (List Nat))
    (valid : rows.all (layout width) = true) (all : cover width family uniform rows = domain width) :
    count s 0 width ≤ ScoreLookup.score w family := by
  apply choice_sound width family uniform w wide short inside free support baseline rows valid
  rw [all]
  simp [domain,Nat.testBit_two_pow_sub_one,inside]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem near_covered : cover 22 0 13 near = domain 22 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem far_covered : cover 23 1 14 far = domain 23 := by decide +kernel

def packs (board : Nat) : Bool :=
  decide (ScoreLookup.score (block board 45 22) 0 + ScoreLookup.score (block board 67 23) 1 ≤ 18)

theorem packed {s : Nat → Bool} {board : Nat} (free : Free s 90) (support : Supports s board)
    (close : packs board = true) : count s 45 45 ≤ 18 := by
  have nearLocal : Local 22 (block board 45 22) (ScoreLookup.score (block board 45 22) 0) := by
    intro t leg sup
    exact local_bound 22 0 13 _ (by decide) (by decide) (Nat.mod_lt _ (by decide)) leg sup
      (bound_sound ForwardCap44.all leg 0 22 (by decide)) near (by decide) near_covered
  have farLocal : Local 23 (block board 67 23) (ScoreLookup.score (block board 67 23) 1) := by
    intro t leg sup
    exact local_bound 23 1 14 _ (by decide) (by decide) (Nat.mod_lt _ (by decide)) leg sup
      (bound_sound ForwardCap44.all leg 0 23 (by decide)) far (by decide) far_covered
  have left : count s 45 22 ≤ ScoreLookup.score (block board 45 22) 0 := block_of_local nearLocal free (by decide)
    (by decide) (fun i _ hi selected => support i (by omega) selected)
  have right : count s 67 23 ≤ ScoreLookup.score (block board 67 23) 1 := block_of_local farLocal free (by decide)
    (by decide) (fun i _ hi selected => support i (by omega) selected)
  have sum := count_append s 45 22 23
  change count s 45 45 = count s 45 22 + count s 67 23 at sum
  have bound : ScoreLookup.score (block board 45 22) 0 + ScoreLookup.score (block board 67 23) 1 ≤ 18 := of_decide_eq_true close
  omega

#print axioms packed
end Erdos142Interval90.PlanePacking
