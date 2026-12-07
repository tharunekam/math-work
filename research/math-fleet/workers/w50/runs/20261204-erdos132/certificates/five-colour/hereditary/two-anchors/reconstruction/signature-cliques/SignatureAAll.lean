module
prelude
public import SignatureA5Page00
public import SignatureA5Page01
public import SignatureA5Page02
public import SignatureA5Page03
public import SignatureA5Page04
public import SignatureA5Page05
public import SignatureA5Page06
public import SignatureA5Page07
public import SignatureA5Page08
public import SignatureA5Page09
public import SignatureA5Page10
public import SignatureA5Page11
public import SignatureA5Page12
public import SignatureA5Page13
public import SignatureA5Page14
public import SignatureA5Page15
public import SignatureA5Page16
public import SignatureA6Page00
public import SignatureA6Page01
public import SignatureA6Page02
public import SignatureA6Page03
public import SignatureA6Page04
public import SignatureA6Page05
public import SignatureA6Page06
public import SignatureA6Page07
public import SignatureA6Page08
public import SignatureA7Page00
public import SignatureA7Page01
public import SignatureA7Page02
public import SignatureA8Page00
public section
namespace Erdos132.SignatureCliques.A
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem pass5 : stage5.all (checkGroup stage5 stage6) = true := by
  change (rows5_00 ++ rows5_01 ++ rows5_02 ++ rows5_03 ++ rows5_04 ++ rows5_05 ++ rows5_06 ++ rows5_07 ++ rows5_08 ++ rows5_09 ++ rows5_10 ++ rows5_11 ++ rows5_12 ++ rows5_13 ++ rows5_14 ++ rows5_15 ++ rows5_16).all (checkGroup stage5 stage6) = true
  simp only [List.all_append,check5_00,check5_01,check5_02,check5_03,check5_04,check5_05,check5_06,check5_07,check5_08,check5_09,check5_10,check5_11,check5_12,check5_13,check5_14,check5_15,check5_16,Bool.true_and]

theorem covers6 : Complete 6 stage5 stage6 := advance (by decide) stage5 stage5 stage6 (base_complete stage5) pass5

theorem pass6 : stage6.all (checkGroup stage6 stage7) = true := by
  change (rows6_00 ++ rows6_01 ++ rows6_02 ++ rows6_03 ++ rows6_04 ++ rows6_05 ++ rows6_06 ++ rows6_07 ++ rows6_08).all (checkGroup stage6 stage7) = true
  simp only [List.all_append,check6_00,check6_01,check6_02,check6_03,check6_04,check6_05,check6_06,check6_07,check6_08,Bool.true_and]

theorem covers7 : Complete 7 stage5 stage7 := advance (by decide) stage5 stage6 stage7 covers6 pass6

theorem pass7 : stage7.all (checkGroup stage7 stage8) = true := by
  change (rows7_00 ++ rows7_01 ++ rows7_02).all (checkGroup stage7 stage8) = true
  simp only [List.all_append,check7_00,check7_01,check7_02,Bool.true_and]

theorem covers8 : Complete 8 stage5 stage8 := advance (by decide) stage5 stage7 stage8 covers7 pass7

theorem pass8 : stage8.all (checkGroup stage8 stage9) = true := by
  change (rows8_00).all (checkGroup stage8 stage9) = true
  exact check8_00

theorem covers9 : Complete 9 stage5 stage9 := advance (by decide) stage5 stage8 stage9 covers8 pass8

theorem no_nine_exteriors (s : Tuple) (size : s.length = 9) (order : s.Pairwise (·>·)) (h : Supported stage5 s) : False := by
  have hit := covers9 s size order h
  cases s with
  | nil => simp at size
  | cons x xs => exact Bool.noConfusion hit

end Erdos132.SignatureCliques.A
#print axioms Erdos132.SignatureCliques.A.covers6
#print axioms Erdos132.SignatureCliques.A.covers7
#print axioms Erdos132.SignatureCliques.A.covers8
#print axioms Erdos132.SignatureCliques.A.no_nine_exteriors
