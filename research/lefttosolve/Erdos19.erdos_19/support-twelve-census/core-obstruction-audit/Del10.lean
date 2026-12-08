module
public import CoreDeletionCode
public import Neg10
import all Neg10

public section
namespace E19Positive.Common10
open E19Negative.Common10

def words (r : List Nat) : List Nat :=
  if r = [193, 50, 74, 164, 324, 1048, 296, 592, 1120, 1920] then [1193492, 853988, 436684, 430424, 467808, 1241832, 1202712, 1589696, 198008, 295164] else
  if r = [193, 70, 274, 28, 292, 168, 328, 592, 1120, 1920] then [1813992, 752172, 1315292, 924788, 1501192, 658084, 185428, 1804336, 712308, 1020984] else
  if r = [193, 134, 266, 324, 152, 304, 552, 592, 1120, 1920] then [354336, 354336, 339332, 151492, 363972, 364116, 366492, 151548, 228948, 1768816] else
  if r = [193, 138, 290, 148, 324, 280, 552, 592, 1120, 1920] then [151064, 348988, 264332, 336548, 183108, 364336, 304232, 307432, 364236, 1769176] else
  if r = [193, 146, 164, 522, 324, 296, 1048, 592, 1120, 1920] then [257488, 149048, 257492, 139332, 133732, 259292, 349316, 259292, 224808, 446132] else
  if r = [193, 274, 164, 522, 324, 152, 296, 592, 1120, 1920] then [333612, 349236, 333612, 366472, 116868, 366472, 339912, 339936, 285612, 1656712] else
  if r = [193, 274, 522, 164, 324, 296, 1048, 592, 1120, 1920] then [182372, 149108, 223988, 182364, 257492, 257744, 366672, 270616, 308056, 863088] else
  if r = [259, 133, 162, 324, 200, 304, 552, 592, 1120, 1920] then [216492, 216492, 364048, 339048, 354184, 354196, 304548, 304548, 367048, 1144392] else
  []

set_option maxHeartbeats 0 in
theorem all_deletions :
    rows.all (fun r => (List.range r.length).all fun i =>
      E19Obstruction.replay (r.eraseIdx i) ((words r)[i]?.getD 0) (fun _ : Fin 5 => 0)) = true := by
  decide +kernel

theorem proper_after_erasing (r : List Nat) (hr : r ∈ rows) (i : Nat) (hi : i < r.length) :
    ∃ zs : List (Nat × Fin 5), zs.map Prod.fst = r.eraseIdx i ∧
      zs.Pairwise (fun p q => p.2 = q.2 → p.1 &&& q.1 = 0) := by
  have all := List.all_eq_true.mp all_deletions r hr
  have yes := List.all_eq_true.mp all i (List.mem_range.mpr hi)
  obtain ⟨zs,exactRows,proper,_⟩ := E19Obstruction.sound _ _
    (E19Obstruction.search_of_replay _ _ _ yes)
  exact ⟨zs,exactRows,proper⟩

#print axioms all_deletions
#print axioms proper_after_erasing
end E19Positive.Common10
