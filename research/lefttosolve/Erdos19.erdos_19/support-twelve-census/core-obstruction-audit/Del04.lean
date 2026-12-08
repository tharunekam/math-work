module
public import CoreDeletionCode
public import Neg04
import all Neg04

public section
namespace E19Positive.Common04
open E19Negative.Common04

def words (r : List Nat) : List Nat :=
  if r = [67, 37, 1034, 1044, 200, 176, 296, 592, 1120, 1920] then [857332, 858292, 1619696, 1620184, 1238941, 1201533, 1616467, 1614163, 1065672, 304332] else
  if r = [67, 49, 1044, 290, 168, 196, 328, 592, 1120, 1920] then [436596, 1241788, 849332, 1604084, 811492, 1209108, 1209108, 1613942, 1346528, 366786] else
  if r = [67, 134, 76, 392, 336, 656, 608, 1184, 2240, 3840] then [1614164, 1586444, 1616696, 1599108, 461584, 1586544, 842736, 1616684, 1803808, 366684] else
  if r = [69, 38, 545, 322, 524, 276, 296, 592, 1120, 1920] then [627936, 627936, 1694392, 1693892, 1694392, 1694392, 264680, 264676, 1831292, 1264680] else
  if r = [69, 41, 38, 1042, 1036, 200, 304, 592, 1120, 1920] then [1241548, 1218416, 1195248, 834236, 1209336, 1589672, 1588472, 1588464, 1728336, 230836] else
  if r = [69, 41, 38, 1042, 1036, 328, 304, 592, 1120, 1920] then [1238948, 1616544, 1616544, 1241792, 1614116, 1589672, 1588472, 1588464, 1800292, 340336] else
  if r = [69, 49, 1034, 290, 44, 1044, 328, 592, 1120, 1920] then [1201684, 1238612, 446736, 1613572, 1207248, 1239732, 1614564, 463572, 1191192, 138692] else
  if r = [69, 74, 131, 140, 2096, 400, 608, 1184, 2240, 3840] then [1586116, 1586116, 1597972, 1597972, 834048, 1599292, 854048, 1614336, 1589040, 264048] else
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
end E19Positive.Common04
