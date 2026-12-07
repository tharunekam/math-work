import PackedFree

namespace Erdos142Interval90.FrontThreeAttainment
open FourTermInterval
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def boards : List Nat :=
  [286654987325894456583614478,
    527651926479910342028390467,
    573264266479212000303608329,
    808082751754294492517855493,
    840301304645853863072199233,
    882586019752448853376159772,
    891850583370924685884354912,
    1014784242204355945732600076,
    1037793955020057918944621592,
    1142945443164186511468114272,
    1146499312162960470330535955,
    1146499312162960470330536003,
    1146499312162960470330536017,
    1146499312162960470330536018,
    1146499312162960470330536144,
    1146619972315809440432091203,
    1148589109220263464667082778]

def attains (w : Nat) : Bool :=
  PackedFree.check 90 w && decide (count w.testBit 0 45 = 21 ∧ count w.testBit 0 12 = 3 ∧
    count w.testBit 45 45 = 17 ∧ count w.testBit 0 90 = 38)

theorem all_attain : boards.all attains = true := by decide +kernel

theorem distinct : boards.Nodup ∧ boards.length = 17 := by decide +kernel

theorem board {w : Nat} (member : w ∈ boards) : Free w.testBit 90 ∧ count w.testBit 0 45 = 21 ∧
    count w.testBit 0 12 = 3 ∧ count w.testBit 45 45 = 17 ∧ count w.testBit 0 90 = 38 := by
  have ok := List.all_eq_true.mp all_attain w member
  simp only [attains,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨PackedFree.sound 90 w ok.1,ok.2⟩

theorem exists_38 : ∃ s : Nat → Bool, Free s 90 ∧ count s 0 45 = 21 ∧ count s 0 12 = 3 ∧
    count s 45 45 = 17 ∧ count s 0 90 = 38 :=
  ⟨(286654987325894456583614478 : Nat).testBit, board (w:=286654987325894456583614478) (by decide +kernel)⟩

#print axioms all_attain
#print axioms distinct
#print axioms board
#print axioms exists_38
end Erdos142Interval90.FrontThreeAttainment
