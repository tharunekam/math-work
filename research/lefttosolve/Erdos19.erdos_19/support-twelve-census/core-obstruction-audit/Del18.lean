module
public import CoreDeletionCode
public import Neg18
import all Neg18

public section
namespace E19Positive.Common18
open E19Negative.Common18

def words (r : List Nat) : List Nat :=
  if r = [1153, 704, 770, 524, 148, 88, 2144, 560, 1344, 2432, 3584] then [5573615, 889443, 3120203, 6748604, 3713703, 3088703, 3819802, 6789604, 4436103, 4431103, 6554302] else
  if r = [1153, 770, 644, 552, 176, 200, 592, 1344, 2144, 2432, 3584] then [5971184, 1290984, 659943, 4158043, 1038043, 1038043, 4165043, 4370144, 2771648, 6418420, 6454904] else
  if r = [1281, 2060, 1090, 280, 580, 1060, 1160, 2128, 352, 2432, 3584] then [5419800, 4468080, 4670800, 857908, 6787300, 4546540, 3218060, 6520600, 1529456, 5614628, 6012176] else
  if r = [1281, 2116, 1154, 2066, 268, 584, 2088, 1104, 352, 2432, 3584] then [6895600, 2040492, 5255600, 2873600, 827356, 4077356, 4483700, 6205556, 1009856, 4793600, 4602100] else
  if r = [13, 193, 522, 532, 1030, 2072, 2144, 1184, 1344, 2432, 3584] then [1832740, 1832740, 1832728, 1832728, 1507452, 1832452, 1832305, 1832305, 1832305, 1832305, 9144805] else
  if r = [13, 193, 522, 532, 1184, 1344, 2054, 2072, 2144, 2432, 3584] then [934180, 1832740, 4371660, 4371660, 5719952, 5719952, 1357452, 1357452, 1358080, 1358080, 6732452] else
  if r = [131, 69, 74, 140, 2128, 656, 608, 1184, 1344, 2432, 3584] then [9145048, 8850228, 8850228, 9145116, 5708476, 5499180, 4213476, 5441180, 5438476, 5708680, 9206680] else
  if r = [137, 2120, 522, 44, 196, 784, 1048, 672, 1344, 2432, 3584] then [3728360, 6954236, 6412352, 4681652, 6600528, 3764176, 4621152, 8377452, 934180, 6295528, 9126680] else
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
end E19Positive.Common18
