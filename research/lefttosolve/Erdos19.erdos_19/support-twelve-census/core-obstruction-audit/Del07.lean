module
public import CoreDeletionCode
public import Neg07
import all Neg07

public section
namespace E19Positive.Common07
open E19Negative.Common07

def words (r : List Nat) : List Nat :=
  if r = [131, 69, 74, 140, 400, 352, 592, 1184, 2240, 3840] then [1619672, 1620232, 1620232, 1619736, 811808, 849116, 849116, 854308, 1769176, 301836] else
  if r = [131, 2096, 74, 2054, 324, 392, 656, 1184, 2240, 3840] then [464332, 854292, 464336, 1616684, 464236, 849592, 833972, 833972, 658196, 366581] else
  if r = [133, 138, 262, 176, 1044, 552, 328, 592, 1120, 1920] then [364048, 364048, 364044, 348964, 336608, 363988, 367048, 152808, 152808, 1803832] else
  if r = [133, 146, 84, 328, 648, 2096, 608, 1184, 2240, 3840] then [1614096, 1614096, 1603944, 1586664, 1589042, 1616672, 451684, 1604163, 1744008, 264184] else
  if r = [133, 386, 76, 2088, 336, 656, 608, 1184, 2240, 3840] then [834236, 1614196, 1216548, 1616664, 1589044, 1209308, 1617784, 1616441, 1345508, 271172] else
  if r = [133, 386, 84, 2088, 328, 656, 608, 1184, 2240, 3840] then [834236, 1614196, 808992, 1616464, 1603944, 1194988, 1617034, 1207464, 1344308, 269972] else
  if r = [133, 386, 100, 2088, 584, 336, 656, 1184, 2240, 3840] then [452232, 1209108, 849792, 1614664, 1588564, 1194948, 436044, 1616582, 872892, 182923] else
  if r = [133, 578, 100, 2088, 336, 392, 656, 1184, 2240, 3840] then [436608, 1604084, 1241808, 1599044, 1589184, 1209288, 1208048, 1616461, 1345148, 270924] else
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
end E19Positive.Common07
