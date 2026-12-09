import PackedAll
import PackedCaseWords
namespace E107.PackedDecision
open E107.PackedUnitCases Fleet107
def splitWords : List Nat := [caseWord 5, caseWord 9, caseWord 11, caseWord 14, caseWord 19, caseWord 20, caseWord 23, caseWord 24, caseWord 28, caseWord 29, caseWord 54, caseWord 61, caseWord 75, caseWord 80, caseWord 84, caseWord 184, caseWord 185, caseWord 191, caseWord 192, caseWord 209, caseWord 336, caseWord 337, caseWord 354, caseWord 444, caseWord 453, caseWord 510, caseWord 513, caseWord 530, caseWord 534, caseWord 563, caseWord 564, caseWord 576, caseWord 578, caseWord 594, caseWord 754, caseWord 762, caseWord 770, caseWord 813, caseWord 843, caseWord 904, caseWord 910, caseWord 963]
def certifiedWords : List Nat := zeroCases.map Sample.word ++ splitWords
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem splitWords_eq : splitWords = [1098, 1105, 1107, 1110, 1122, 1123, 1126, 1128, 1132, 1133, 1384, 1605, 1624, 1635, 1640, 3145, 3146, 3155, 3156, 3181, 5195, 5196, 5224, 6504, 6728, 8772, 8776, 8803, 8808, 9062, 9064, 9291, 9293, 9320, 11337, 11348, 11363, 12616, 12872, 13385, 13394, 13896] := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem distinct_143 : certifiedWords.length = 143 ∧ certifiedWords.Nodup := by
  unfold certifiedWords
  rw [splitWords_eq]
  decide +kernel
#print axioms distinct_143
end E107.PackedDecision
