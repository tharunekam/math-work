import MandatoryWindows
import ImplicitNineteen

namespace Erdos142Interval90.MandatoryThreeCuts
open FourTermInterval FourTermInterval.Extrema FourTermInterval.GroupedMask
open Erdos142Interval90.MandatoryWindows Erdos142Interval90.MandatoryCapacity
open Erdos142Interval90.PhysicalDecision Erdos142Interval90.ImplicitTwelve

def straight (board start n : Nat) : Frame := ⟨n,block board start n,fun i=>start+i⟩

private theorem straight_population (s : Nat → Bool) (board start n : Nat) :
    population (straight board start n) s=count s start n := by
  simp only [population,straight,count_translate,Nat.zero_add]

private theorem straight_valid {s : Nat → Bool} {board : Nat} (free : Free s 90)
    (support : Supports s board) (start n : Nat) (small : n≤23) (within : start+n≤90) :
    Valid (straight board start n) s := by
  have bounded : block board start n < 2^23 := Nat.lt_of_lt_of_le
    (Nat.mod_lt _ (Nat.pow_pos (by decide : 0<2))) (Nat.pow_le_pow_right Nat.zero_lt_two small)
  have fits (i : Nat) (hi : i<n) : start+i<90 := by omega
  refine ⟨small,bounded,free_translate free within,fits,?_⟩
  intro i room on
  change i<n at room
  change s (start+i)=true at on
  change (block board start n).testBit i=true
  simpa only [block,Nat.testBit_mod_two_pow,decide_eq_true room,Bool.true_and,
    Nat.testBit_shiftRight] using support (start+i) (by omega) on

def contiguous (board n goal : Nat) :=
  pairSites (straight board 45 n) (straight board (45+n) (45-n)) goal

private theorem contiguous_known {s : Nat → Bool} {board : Nat} (free : Free s 90)
    (support : Supports s board) (n goal : Nat) (small : n≤23) (large : 45-n≤23)
    (counter : goal<count s 45 45) : Known s (contiguous board n goal) := by
  apply pair_known _ _ _ (straight_valid free support 45 n small (by omega))
    (straight_valid free support (45+n) (45-n) large (by omega)) _ counter
  rw [straight_population,straight_population]
  have joined := count_append s 45 n (45-n)
  simpa only [show n+(45-n)=45 by omega] using joined

def residue (board b start n : Nat) : Frame :=
  ⟨n,ImplicitNineteen.residue board b start n,fun i=>2*(start+i)+b⟩

private theorem residue_population (s : Nat → Bool) (board b start n : Nat) :
    population (residue board b start n) s=count (part s b) start n := by
  change count (fun i=>part s b (start+i)) 0 n=count (part s b) start n
  simp only [count_translate,Nat.zero_add]

private theorem residue_valid {s : Nat → Bool} {board : Nat} (free : Free s 90)
    (support : Supports s board) (b start n : Nat)
    (parity : b≤1) (small : n≤23) (within : start+n≤45) : Valid (residue board b start n) s := by
  have legal : Free (fun i=>part s b (start+i)) n := free_translate (part_free free parity) within
  have bounded : ImplicitNineteen.residue board b start n < 2^23 :=
    Nat.lt_of_lt_of_le (TruthColumns.mask_bounded _ _ _) (Nat.pow_le_pow_right Nat.zero_lt_two small)
  have fits (i : Nat) (hi : i<n) : 2*(start+i)+b<90 := by omega
  refine ⟨small,bounded,legal,fits,?_⟩
  intro i room on
  change i<n at room
  change s (2*(start+i)+b)=true at on
  change (mask (part board.testBit b) start n).testBit i = true
  rw [mask_testBit _ _ _ _ room]
  exact support _ (by omega) on

def parityPair (board goal : Nat) := pairSites (residue board 1 22 23) (residue board 0 23 22) goal

private theorem parity_known {s : Nat → Bool} {board : Nat} (free : Free s 90)
    (support : Supports s board) (goal : Nat) (counter : goal<count s 45 45) :
    Known s (parityPair board goal) := by
  apply pair_known _ _ _ (residue_valid free support 1 22 23 (by decide) (by decide) (by decide))
    (residue_valid free support 0 23 22 (by decide) (by decide) (by decide)) _ counter
  rw [residue_population,residue_population]
  have split : count s 46 44=count (part s 0) 23 22+count (part s 1) 23 22 := count_split s 23 22
  have odd : count (part s 1) 22 23=(if s 45 then 1 else 0)+count (part s 1) 23 22 := rfl
  have front : count s 45 45=(if s 45 then 1 else 0)+count s 46 44 := rfl
  omega

def three (board goal : Nat) := contiguous board 22 goal ||| contiguous board 23 goal ||| parityPair board goal

theorem three_known {s : Nat → Bool} {board goal : Nat} (free : Free s 90) (support : Supports s board)
    (counter : goal<count s 45 45) : Known s (three board goal) :=
  combine_known (combine_known (contiguous_known free support 22 goal (by decide) (by decide) counter)
    (contiguous_known free support 23 goal (by decide) (by decide) counter)) (parity_known free support goal counter)

def additions (on board goal : Nat) :=
  let forced := three board goal
  forced ^^^ (forced &&& on)

theorem additions_known {s : Nat → Bool} {board goal : Nat} (on : Nat)
    (free : Free s 90) (support : Supports s board) (counter : goal<count s 45 45) :
    Known s (additions on board goal) := by
  intro i hit
  apply three_known free support counter i
  cases needed : (three board goal).testBit i
  · simp [additions,Nat.testBit_xor,Nat.testBit_and,needed] at hit
  · rfl

/-- The production marker needs neither an external catalogue nor individual cutoff rechecks. -/
theorem propagated {s : Nat → Bool} {on board goal : Nat} {next : Nat → Nat → Bool}
    (free : Free s 90) (held : Known s on) (support : Supports s board)
    (resume : ∀ known allowed,Known s known → Supports s allowed →
      next known allowed=true → count s 45 45≤goal)
    (ok : step next on board (additions on board goal)=true) : count s 45 45≤goal :=
  step_sound free held support (additions_known on free support) resume ok

#print axioms propagated
end Erdos142Interval90.MandatoryThreeCuts
