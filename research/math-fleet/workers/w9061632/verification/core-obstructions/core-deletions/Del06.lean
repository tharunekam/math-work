module
public import CoreDeletionCode
public import Neg06
import all Neg06

public section
namespace E19Positive.Common06
open E19Negative.Common06

def words (r : List Nat) : List Nat :=
  if r = [81, 98, 324, 392, 584, 2096, 656, 1184, 2240, 3840] then [451696, 849332, 1599084, 461736, 1616448, 1585448, 446184, 832472, 1031832, 355236] else
  if r = [81, 98, 2068, 2088, 580, 1096, 656, 1184, 2240, 3840] then [464696, 451736, 832364, 808372, 1617096, 1604784, 849164, 853972, 1143792, 311436] else
  if r = [81, 146, 388, 328, 648, 2096, 608, 1184, 2240, 3840] then [1216448, 834332, 1614084, 811736, 1616448, 1616696, 461808, 1613972, 1344108, 264232] else
  if r = [81, 322, 148, 100, 392, 584, 2096, 1184, 2240, 3840] then [1218292, 464684, 833684, 855816, 433992, 855284, 1620284, 1247936, 1696936, 232092] else
  if r = [81, 386, 76, 148, 648, 2096, 608, 1184, 2240, 3840] then [1216464, 1614048, 811696, 1614108, 1613938, 854116, 445248, 1588967, 1331972, 263972] else
  if r = [81, 386, 100, 148, 328, 648, 2096, 1184, 2240, 3840] then [1202712, 464684, 849308, 808944, 433992, 855284, 842784, 1247712, 1696936, 310188] else
  if r = [81, 578, 148, 100, 648, 1096, 2096, 1184, 2240, 3840] then [1589696, 1201836, 1207464, 1617116, 433372, 855284, 1599164, 1247936, 1768792, 228972] else
  if r = [97, 70, 88, 259, 517, 138, 148, 296, 560, 960] then [155436, 365436, 229336, 368292, 310792, 349336, 224836, 149332, 124832, 689680] else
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
end E19Positive.Common06
