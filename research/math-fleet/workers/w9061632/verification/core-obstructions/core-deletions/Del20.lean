module
public import CoreDeletionCode
public import Neg20
import all Neg20

public section
namespace E19Positive.Common20
open E19Negative.Common20

def words (r : List Nat) : List Nat :=
  if r = [193, 776, 74, 644, 1064, 324, 1104, 2072, 2144, 2432, 3584] then [5107360, 6287392, 4348728, 2789904, 6731808, 5171180, 6290528, 1314332, 6415528, 1120884, 927388] else
  if r = [193, 832, 74, 644, 268, 1064, 1104, 2072, 2144, 2432, 3584] then [5170860, 5170860, 6727903, 5105684, 6665084, 6733303, 6732428, 5220202, 6295528, 3470404, 2808028] else
  if r = [2051, 1029, 1034, 2060, 304, 208, 672, 832, 1120, 2432, 3584] then [2008992, 2008992, 2008992, 2008992, 931836, 931836, 919336, 919336, 2232352, 2232460, 366836] else
  if r = [2051, 49, 770, 44, 84, 644, 1284, 2072, 2144, 2432, 3584] then [2229524, 2307648, 8675448, 2326332, 2326332, 9065292, 9065292, 6658496, 6658496, 1381996, 1381996] else
  if r = [2051, 88, 276, 1064, 1154, 770, 2060, 2096, 1344, 2432, 3584] then [4346664, 2184132, 621652, 2183652, 6657464, 6657244, 4358320, 4358320, 6722224, 1061401, 1061401] else
  if r = [2053, 1288, 2114, 276, 1156, 584, 2088, 1104, 352, 2432, 3584] then [4483700, 4483628, 4607300, 1242784, 5302004, 4077956, 4561504, 6127856, 1164456, 5574628, 4515376] else
  if r = [2053, 82, 772, 584, 304, 656, 1344, 2072, 2144, 2432, 3584] then [2167024, 2233264, 6719864, 2233304, 670804, 6661524, 6724024, 6661521, 6661521, 6787540, 6787540] else
  if r = [2053, 98, 1156, 584, 304, 2088, 2128, 672, 1344, 2432, 3584] then [6659872, 2323264, 6659864, 6210404, 1522904, 6721236, 6658736, 6724264, 6736764, 4002363, 4002363] else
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
end E19Positive.Common20
