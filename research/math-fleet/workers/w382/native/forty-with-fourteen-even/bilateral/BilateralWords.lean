import Bilateral

namespace Erdos142Interval90.Bilateral
open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.FourteenPrefixes

set_option maxRecDepth 100000

def winners : List Nat := [1142929420473210491642393655,1146581884464731465630377271,1144363000064606898975004855,1128447997152497710014780087,1128447997152497710014781623,1128447997152497710014782007,1128447997152497710014782103,1142955106987873260111254199,1142955106987873260111255735,1142955106987873260111256119,1142955106987873260111256215,1146581884446717147635372727,1146581884446717147635374263,1146581884446717147635374647,1146581884446717147635374743,1147488578811428119516402359,1147488578811428119516403895,1147488578811428119516404279,1147488578811428119516404375,1142068974034129880467397175]

def verifies (w : Nat) : Bool := PackedFree.check 90 w && decide (w < 2^90 ∧ count w.testBit 0 90 = 38 ∧ count (evens w.testBit) 0 23 = 14 ∧ count (evens (reflect w.testBit)) 0 23 = 14)

theorem winners_verified : winners.all verifies = true := by decide +kernel

theorem distinct_twenty : winners.length = 20 ∧ winners.Nodup := by decide +kernel

theorem realizes {w : Nat} (member : w ∈ winners) : Free w.testBit 90 ∧ w < 2^90 ∧ count w.testBit 0 90 = 38 ∧ count (evens w.testBit) 0 23 = 14 ∧ count (evens (reflect w.testBit)) 0 23 = 14 := by
  have h := List.all_eq_true.mp winners_verified w member
  change (PackedFree.check 90 w && decide _) = true at h
  rw [Bool.and_eq_true] at h
  exact ⟨PackedFree.sound 90 w h.1, of_decide_eq_true h.2⟩

end Erdos142Interval90.Bilateral
