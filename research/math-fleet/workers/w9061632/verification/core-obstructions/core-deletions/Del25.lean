module
public import CoreDeletionCode
public import Neg25
import all Neg25

public section
namespace E19Positive.Common25
open E19Negative.Common25

def words (r : List Nat) : List Nat :=
  if r = [545, 642, 292, 196, 2088, 1168, 776, 592, 1120, 2432, 3584] then [2027412, 3580432, 1139508, 1788516, 4639628, 5614440, 2808952, 2186660, 6974752, 6794460, 6921280] else
  if r = [545, 642, 536, 292, 196, 1064, 1168, 1344, 2144, 2432, 3584] then [6657996, 6038096, 6723704, 1691988, 756992, 2229360, 3168352, 680736, 3756988, 3781492, 9144492] else
  if r = [545, 770, 524, 52, 280, 208, 2144, 1184, 1344, 2432, 3584] then [6320884, 7595684, 9158952, 4370540, 5720528, 1694336, 3294852, 3294852, 2233360, 2233360, 8069492] else
  if r = [577, 2114, 1092, 776, 656, 1058, 2084, 168, 304, 448, 3584] then [4175548, 5747628, 5747628, 8932528, 8932528, 339736, 339736, 302836, 302836, 1599116, 924836] else
  if r = [577, 280, 2114, 532, 200, 2060, 2096, 800, 1344, 2432, 3584] then [2182896, 1155032, 1045804, 6087280, 1287304, 6724892, 4346836, 6786504, 6969740, 1537176, 3792376] else
  if r = [577, 518, 74, 84, 552, 2192, 1296, 1184, 2336, 448, 3584] then [9643816, 366596, 366596, 278992, 338992, 4657440, 4657440, 3033960, 3033960, 1831992, 1693972] else
  if r = [577, 656, 770, 524, 84, 2072, 2144, 304, 1344, 2432, 3584] then [5422980, 5594728, 3720228, 3298728, 1489308, 5998680, 5510528, 1769336, 5630576, 4658080, 9151152] else
  if r = [641, 2144, 162, 148, 584, 292, 1064, 560, 1344, 2432, 3584] then [3023020, 5088736, 5186100, 6443700, 5217400, 5186800, 4636800, 6434300, 3980556, 7858456, 6554900] else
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
end E19Positive.Common25
