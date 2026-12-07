import Mutual21Page00
import Mutual21Page01
import Mutual21Page02
import Mutual21Page03
import Mutual21Page04
import Mutual21Page05
import Mutual21Page06
import Mutual21Page07
import Mutual21Page08
import Mutual21Page09
import Mutual21Page10
import Mutual21Page11
import Mutual21Page12
import Mutual21Page13
import Mutual21Page14
import Mutual21Page15
import Mutual21Page16
import Mutual21Page17
import Mutual21Page18
import Mutual21Page19
import Mutual21Page20
import Mutual21Page21
import Mutual21Page22
import Mutual21Page23
import Mutual21Page24
import Mutual21Page25
import Mutual21Page26
import Mutual21Page27
import Mutual21Page28
import Mutual21Page29
import Mutual21Page30
import Mutual21Page31
import Mutual21Page32
import Mutual21Page33
import Mutual21Page34
import Mutual21Page35
import Mutual21Page36
import Mutual21Page37
import Mutual21Page38
import Mutual21Page39
import Mutual21Page40
import Mutual21Page41
import Mutual21Page42
import Mutual21Page43
import Mutual21Page44
import Mutual21Page45
import Mutual21Page46

namespace Erdos142Interval90.Mutual21
open Erdos142Interval90.SparseMidpoint

def residualPairs : List Row := rows00 ++ rows01 ++ rows02 ++ rows03 ++ rows04 ++ rows05 ++ rows06 ++ rows07 ++ rows08 ++ rows09 ++ rows10 ++ rows11 ++ rows12 ++ rows13 ++ rows14 ++ rows15 ++ rows16 ++ rows17 ++ rows18 ++ rows19 ++ rows20 ++ rows21 ++ rows22 ++ rows23 ++ rows24 ++ rows25 ++ rows26 ++ rows27 ++ rows28 ++ rows29 ++ rows30 ++ rows31 ++ rows32 ++ rows33 ++ rows34 ++ rows35 ++ rows36 ++ rows37 ++ rows38 ++ rows39 ++ rows40 ++ rows41 ++ rows42 ++ rows43 ++ rows44 ++ rows45 ++ rows46

private theorem table_sound : residualPairs.all soundRow = true := by
  simp only [residualPairs,List.all_append,rows00_sound,rows01_sound,rows02_sound,rows03_sound,rows04_sound,rows05_sound,rows06_sound,rows07_sound,rows08_sound,rows09_sound,rows10_sound,rows11_sound,rows12_sound,rows13_sound,rows14_sound,rows15_sound,rows16_sound,rows17_sound,rows18_sound,rows19_sound,rows20_sound,rows21_sound,rows22_sound,rows23_sound,rows24_sound,rows25_sound,rows26_sound,rows27_sound,rows28_sound,rows29_sound,rows30_sound,rows31_sound,rows32_sound,rows33_sound,rows34_sound,rows35_sound,rows36_sound,rows37_sound,rows38_sound,rows39_sound,rows40_sound,rows41_sound,rows42_sound,rows43_sound,rows44_sound,rows45_sound,rows46_sound,Bool.and_self]

theorem exact_multiplicity {r : Row} (mem : r ∈ residualPairs) :
    (crossingProgressions r).length = r.multiplicity ∧ 4 ≤ r.multiplicity ∧ r.multiplicity ≤ 26 :=
  of_decide_eq_true (List.all_eq_true.mp table_sound r mem)

theorem no_residual_pair {r : Row} (mem : r ∈ residualPairs) {s : Nat → Bool} (free : Free s 90)
    (includes : ∀ i < 90, site r i = true → s i = true) : False := by
  have size := exact_multiplicity mem
  cases eq : crossingProgressions r with
  | nil =>
    have h : (crossingProgressions r).length = 0 := by simp [eq]
    omega
  | cons c cs =>
    have h : c ∈ crossingProgressions r := by simp [eq]
    obtain ⟨physical,seen⟩ := List.mem_filter.mp h
    exact chosen_impossible physical seen free includes

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem extremal_rows : residualPairs.length = 4433 ∧
    residualPairs.filter (fun r => decide (r.multiplicity = 4)) = [⟨15152732232795,29755708651703,4⟩] ∧
    residualPairs.filter (fun r => decide (r.multiplicity = 26)) = [⟨4757549070519,4757549070519,26⟩,⟨13416204217699,26832408435398,26⟩] := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem histogram : (List.range 27).map (fun n => residualPairs.countP (fun r => decide (r.multiplicity = n))) =
    [0,0,0,0,1,4,13,41,82,177,243,448,552,612,580,506,374,307,236,130,77,28,14,4,2,0,2] := by decide +kernel

#print axioms exact_multiplicity
#print axioms no_residual_pair
#print axioms extremal_rows
#print axioms histogram
end Erdos142Interval90.Mutual21
