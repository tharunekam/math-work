import TruthSelections

namespace Erdos142Interval90.CrossingMatrix
open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.TruthColumns

structure Row where
  start : Nat
  step : Nat
  positive : 0 < step
  inside : start+3*step < 90

def Row.points (r : Row) := [r.start, r.start+r.step, r.start+2*r.step, r.start+3*r.step]

def leftAt (mask point : Nat) := if point < 45 then mask.testBit point else true

def rightAt (universe : Nat) (column : Nat → Nat) (point : Nat) :=
  if point < 45 then universe else column (point-45)

def Row.rightBits (r : Row) (universe : Nat) (column : Nat → Nat) : Nat :=
  ((rightAt universe column r.start &&& rightAt universe column (r.start+r.step)) &&&
    rightAt universe column (r.start+2*r.step)) &&& rightAt universe column (r.start+3*r.step)

def Row.reduce (r : Row) (universe : Nat) (column : Nat → Nat) (left candidates : Nat) : Nat :=
  if r.points.all (leftAt left) then candidates ^^^ (candidates &&& r.rightBits universe column)
  else candidates

/-- A right half represented by a column index survives a crossing row
whenever the selected left sites and the represented right half occur
together in an actual progression-free selection. -/
theorem Row.preserves (r : Row) {s : Nat → Bool} (free : Free s 90)
    {universe index left candidates : Nat} {column : Nat → Nat}
    (original : ∀ j < 45, (column j).testBit index = s (45+j))
    (retained : ∀ j < 45, left.testBit j = true → s j = true)
    (live : candidates.testBit index = true) : (r.reduce universe column left candidates).testBit index = true := by
  by_cases active : r.points.all (leftAt left) = true
  · have clear : (r.rightBits universe column).testBit index = false := by
      apply Bool.eq_false_iff.mpr
      intro hit
      simp only [Row.rightBits,Nat.testBit_and,Bool.and_eq_true] at hit
      obtain ⟨⟨⟨p0,p1⟩,p2⟩,p3⟩ := hit
      have selected (point : Nat) (room : point < 90) (member : point ∈ r.points)
          (observed : (rightAt universe column point).testBit index = true) : s point = true := by
        by_cases early : point < 45
        · apply retained point early
          simpa only [leftAt,if_pos early] using List.all_eq_true.mp active point member
        · have eq := original (point-45) (by omega)
          rw [show 45+(point-45)=point by omega] at eq
          exact eq.symm.trans (by simpa only [rightAt,if_neg early] using observed)
      have room := r.inside
      exact free r.start r.step r.positive room
        (selected _ (by omega) (by simp [Row.points]) p0)
        (selected _ (by omega) (by simp [Row.points]) p1)
        (selected _ (by omega) (by simp [Row.points]) p2)
        (selected _ room (by simp [Row.points]) p3)
    simp [Row.reduce,active,Nat.testBit_xor,Nat.testBit_and,live,clear]
  · simpa only [Row.reduce,if_neg active] using live

def filter (universe : Nat) (column : Nat → Nat) (left : Nat) : Nat → List Row → Nat
  | candidates, [] => candidates
  | candidates, r::rest => filter universe column left (r.reduce universe column left candidates) rest

theorem filter_preserves {s : Nat → Bool} (free : Free s 90)
    {universe index left : Nat} {column : Nat → Nat}
    (original : ∀ j < 45, (column j).testBit index = s (45+j))
    (retained : ∀ j < 45, left.testBit j = true → s j = true)
    (rows : List Row) (candidates : Nat) (live : candidates.testBit index = true) :
    (filter universe column left candidates rows).testBit index = true := by
  induction rows generalizing candidates with
  | nil => exact live
  | cons r rest ih => exact ih _ (r.preserves free original retained live)

def Represents (universe : Nat) (column : Nat → Nat) (s : Nat → Bool) : Prop :=
  ∃ i, universe.testBit i = true ∧ ∀ j < 45, (column j).testBit i = s (45+j)

theorem excluded {s : Nat → Bool} (free : Free s 90) (universe : Nat) (column : Nat → Nat)
    (represented : Represents universe column s) (left : Nat)
    (retained : ∀ j < 45, left.testBit j = true → s j = true)
    (rows : List Row) (empty : filter universe column left universe rows = 0) : False := by
  obtain ⟨index,live,original⟩ := represented
  have survived := filter_preserves (universe := universe) free original retained rows universe live
  rw [empty] at survived
  exact Bool.noConfusion (show false = true by simpa only [Nat.zero_testBit] using survived)

end Erdos142Interval90.CrossingMatrix
