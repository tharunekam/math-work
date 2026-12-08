module
public import CoreDeletionCode
public import Neg26
import all Neg26

public section
namespace E19Positive.Common26
open E19Negative.Common26

def words (r : List Nat) : List Nat :=
  if r = [67, 1030, 522, 784, 672, 2116, 1096, 208, 352, 2432, 3584] then [1804044, 1651684, 3306764, 4659492, 4659492, 7660772, 5735096, 1599048, 1599048, 7663196, 8277132] else
  if r = [67, 1156, 648, 290, 2066, 580, 1096, 336, 2144, 2432, 3584] then [4338620, 2764852, 2764852, 6065864, 6065864, 6304976, 6304976, 2789976, 4079368, 6968988, 4371652] else
  if r = [67, 2054, 546, 1288, 1168, 580, 200, 336, 1120, 2432, 3584] then [2020448, 1989964, 955584, 4446992, 4446992, 5932736, 3539728, 3539728, 2127988, 6223352, 4781028] else
  if r = [67, 704, 148, 552, 138, 76, 2128, 1184, 1344, 2432, 3584] then [8848715, 9156938, 5604604, 9161604, 9161554, 8849102, 9101103, 8473579, 5729302, 9098579, 9163579] else
  if r = [69, 134, 1044, 2084, 776, 200, 592, 672, 1344, 2432, 3584] then [4614228, 5564148, 8694148, 8394148, 2339180, 680920, 2243480, 3181176, 3180980, 3368676, 3393636] else
  if r = [769, 26, 1154, 524, 276, 296, 560, 704, 1344, 2432, 3584] then [9010764, 9168300, 7545900, 8724760, 5732260, 5732260, 8733260, 3819800, 8483300, 8483300, 9132300] else
  if r = [769, 50, 296, 592, 644, 1284, 2054, 2072, 2144, 2432, 3584] then [9157628, 2321632, 1146676, 4271176, 6732460, 6732240, 2233172, 2233172, 2233172, 1358277, 1358277] else
  if r = [769, 518, 74, 2128, 1120, 648, 268, 1296, 2336, 448, 3584] then [336684, 186208, 7216760, 3098860, 3098860, 4781008, 367096, 212296, 212296, 1343336, 1826452] else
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
end E19Positive.Common26
