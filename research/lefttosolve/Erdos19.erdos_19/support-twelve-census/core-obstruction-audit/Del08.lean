module
public import CoreDeletionCode
public import Neg08
import all Neg08

public section
namespace E19Positive.Common08
open E19Negative.Common08

def words (r : List Nat) : List Nat :=
  if r = [133, 1090, 44, 1044, 648, 400, 608, 1184, 2240, 3840] then [714732, 1105172, 874792, 1730184, 873967, 1804232, 714091, 915672, 853967, 1201596] else
  if r = [137, 146, 546, 1036, 196, 304, 328, 592, 1120, 1920] then [186672, 224232, 366464, 186736, 366696, 366664, 139308, 269988, 258108, 1344357] else
  if r = [137, 148, 162, 273, 1034, 324, 552, 592, 1120, 1920] then [183732, 209292, 259336, 259288, 124832, 121816, 149832, 155316, 124836, 1202805] else
  if r = [137, 148, 1034, 194, 324, 552, 304, 592, 1120, 1920] then [184332, 149196, 184336, 366472, 278992, 223988, 271492, 187092, 271608, 923836] else
  if r = [137, 194, 524, 324, 176, 296, 592, 1048, 1120, 1920] then [222964, 347944, 218292, 280788, 355284, 349236, 224332, 364108, 339316, 1347388] else
  if r = [137, 546, 388, 56, 584, 336, 656, 1184, 2240, 3840] then [752164, 924792, 1346448, 924832, 1813444, 1032492, 872092, 1804162, 557743, 1020981] else
  if r = [137, 642, 44, 1092, 1048, 400, 608, 1184, 2240, 3840] then [714932, 1343416, 874592, 714736, 1652164, 1805232, 557996, 447236, 810592, 858316] else
  if r = [137, 642, 148, 1036, 56, 1104, 608, 1184, 2240, 3840] then [1804336, 1804336, 1804332, 1651464, 1263964, 1490336, 634172, 1724016, 1202164, 1196172] else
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
end E19Positive.Common08
