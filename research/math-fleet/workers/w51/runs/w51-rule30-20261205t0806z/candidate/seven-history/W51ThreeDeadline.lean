import W51ThreePhysical

/-! Before age 3934, every singleton occurrence of history 8198
has eastern triple white, white, black. Row-wide bit masks test every
spatial position simultaneously. -/

namespace W51.ThreeDeadline

open W51.ThreePhysical W51.Gap16Packed.Spacetime W51.Word13

private def align (A k : Nat) := W51.ThreeRows.sample (A+k) <<< (17-k)
private def hits (A : Nat) : Nat :=
  let black := align A 1 &&& align A 2 &&& align A 13
  let white := align A 0 ||| align A 3 ||| align A 4 ||| align A 5 ||| align A 6 ||| align A 7 ||| align A 8 ||| align A 9 ||| align A 10 ||| align A 11 ||| align A 12
  black ^^^ (black &&& white)

private def Valid (A : Nat) : Prop :=
  let row := W51.ThreeRows.sample (A+14)
  (hits A &&& ((row <<< 2) ||| (row <<< 1)))=0 ∧ (hits A &&& row)=hits A

private instance (A : Nat) : Decidable (Valid A) := by unfold Valid; infer_instance

set_option maxRecDepth 26000 in
set_option maxHeartbeats 200000000 in
private theorem before_table : ∀ a : Fin 3920, Valid a.val := by decide +kernel

private theorem exterior (s : Nat → Int → Bool) (start : ∀ x, s 0 x=decide (x=0)) (update : Evolves s) :
    ∀ t x, x < -(t : Int) → s t x=false := by
  intro t
  induction t with
  | zero => intro x hx; rw [start]; exact decide_eq_false (by omega)
  | succ t ih =>
    intro x hx
    rw [update,ih (x-1) (by omega),ih x (by omega),ih (x+1) (by omega)]
    rfl

private theorem shifted (s : Nat → Int → Bool) (start : ∀ x, s 0 x=decide (x=0)) (update : Evolves s)
    (t d j : Nat) (short : t≤3934) :
    (W51.ThreeRows.sample t <<< d).testBit j=s t ((j : Int)-(d : Int)-(t : Int)) := by
  rw [Nat.testBit_shiftLeft]
  by_cases ok : d≤j
  · rw [decide_eq_true ok,Bool.true_and,W51.ThreeRows.correct t short,physical s start update]
    exact congrArg (s t) (by omega)
  · rw [decide_eq_false ok,Bool.false_and]
    exact (exterior s start update t _ (by omega)).symm

/-- The last driver to acquire a second triple has a unique triple at
every site through age 3933. -/
theorem before (s : Nat → Int → Bool) (start : ∀ x, s 0 x=decide (x=0)) (update : Evolves s)
    (A : Nat) (c : Int) (short : A+14<3934) (h : History s 8198 A c) : read s (A+14) c=4 := by
  have black := h 1 (by decide)
  change s (A+1) c=true at black
  have lower : -((A+1 : Nat) : Int)≤c := by
    apply Classical.byContradiction
    intro failure
    rw [exterior s start update (A+1) c (by omega)] at black
    contradiction
  let j := (c+(A : Int)+17).toNat
  have foot : (j : Int)=c+(A : Int)+17 := Int.toNat_of_nonneg (by omega)
  have atK (k : Nat) (hk : k<14) : (align A k).testBit j=(8198 : Nat).testBit k := by
    unfold align
    rw [shifted s start update (A+k) (17-k) j (by omega),
      show (j : Int)-((17-k : Nat) : Int)-((A+k : Nat) : Int)=c by omega]
    exact h k hk
  have matchBit : (hits A).testBit j=true := by
    simp only [hits,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,atK 0 (by decide),atK 1 (by decide),atK 2 (by decide),atK 3 (by decide),atK 4 (by decide),atK 5 (by decide),atK 6 (by decide),atK 7 (by decide),atK 8 (by decide),atK 9 (by decide),atK 10 (by decide),atK 11 (by decide),atK 12 (by decide),atK 13 (by decide)] <;> decide
  obtain ⟨clear,filled⟩ := before_table ⟨A,by omega⟩
  let row := W51.ThreeRows.sample (A+14)
  change hits A &&& ((row <<< 2) ||| (row <<< 1))=0 at clear
  change hits A &&& row=hits A at filled
  have none := congrArg (fun x : Nat => x.testBit j) clear
  have third := congrArg (fun x : Nat => x.testBit j) filled
  change (hits A &&& ((row <<< 2) ||| (row <<< 1))).testBit j=(0 : Nat).testBit j at none
  change (hits A &&& row).testBit j=(hits A).testBit j at third
  rw [Nat.testBit_and,matchBit,Bool.true_and,Nat.testBit_or,Nat.zero_testBit] at none
  rw [Nat.testBit_and,matchBit,Bool.true_and] at third
  have fr (k : Nat) : (row <<< k).testBit j=s (A+14) (c+3-(k : Int)) := by
    rw [show (row <<< k).testBit j=s (A+14) ((j : Int)-(k : Int)-((A+14 : Nat) : Int)) from
      shifted s start update (A+14) k j (by omega)]
    exact congrArg (s (A+14)) (by omega)
  rw [fr 2,fr 1,show c+3-(2 : Int)=c+1 by omega,
      show c+3-(1 : Int)=c+2 by omega] at none
  have last : row.testBit j=s (A+14) (c+3) := by simpa using fr 0
  rw [last] at third
  cases e : s (A+14) (c+1) <;> cases f : s (A+14) (c+2) <;> simp_all [read,Bool.toNat]

/-- The integer 3934 is exactly the first complete time for ambiguous
length-fourteen eastern triples, conditional only on the finite witness pages. -/
theorem sharp (s : Nat → Int → Bool) (start : ∀ x, s 0 x=decide (x=0)) (update : Evolves s)
    (checked : ∀ k, k<64 → W51.ThreeWitness.Page k) (T : Nat) : CompleteAt s T ↔ 3934≤T := by
  constructor
  · intro complete
    apply Classical.byContradiction
    intro early
    obtain ⟨a,b,c,d,ha,hb,x,y,ne⟩ := complete 8198 (by decide) (by decide) (by decide)
    exact ne ((before s start update a c (by omega) x).trans (before s start update b d (by omega) y).symm)
  · exact coverage s start update checked T

#print axioms before
#print axioms sharp
end W51.ThreeDeadline
