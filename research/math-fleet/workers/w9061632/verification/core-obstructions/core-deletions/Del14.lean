module
public import CoreDeletionCode
public import Neg14
import all Neg14

public section
namespace E19Positive.Common14
open E19Negative.Common14

def words (r : List Nat) : List Nat :=
  if r = [321, 386, 140, 84, 1096, 656, 608, 1184, 2240, 3840] then [1216444, 1241464, 834308, 809316, 1616736, 1604332, 854308, 849116, 1344332, 339664] else
  if r = [321, 386, 268, 304, 580, 648, 1104, 1184, 2240, 3840] then [367116, 354116, 151792, 124792, 349232, 336736, 366832, 364336, 139336, 854180] else
  if r = [321, 386, 268, 304, 580, 1096, 656, 1184, 2240, 3840] then [366736, 339696, 149292, 124792, 279232, 304232, 259336, 264336, 264336, 1104180] else
  if r = [321, 578, 388, 296, 560, 648, 1104, 1184, 2240, 3840] then [347992, 265336, 339732, 152064, 151472, 258696, 301696, 302436, 338948, 924080] else
  if r = [385, 74, 84, 134, 2088, 656, 608, 1184, 2240, 3840] then [1614048, 1603988, 1589108, 1614116, 854108, 1598963, 446464, 1209084, 1346429, 258964] else
  if r = [385, 74, 134, 100, 2088, 336, 656, 1184, 2240, 3840] then [1599167, 1588572, 810448, 1617856, 842696, 812308, 1605211, 1613537, 830816, 300917] else
  if r = [385, 518, 266, 276, 608, 1096, 656, 1184, 2240, 3840] then [367108, 367116, 363492, 367116, 366681, 364292, 354316, 336662, 336662, 1341636] else
  if r = [385, 1090, 268, 532, 648, 336, 608, 1184, 2240, 3840] then [364732, 303992, 224816, 149792, 257472, 366832, 304581, 269972, 269972, 1031696] else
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
end E19Positive.Common14
