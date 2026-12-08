module
public import CoreDeletionCode
public import Neg22
import all Neg22

public section
namespace E19Positive.Common22
open E19Negative.Common22

def words (r : List Nat) : List Nat :=
  if r = [259, 546, 1030, 772, 1160, 1104, 2120, 2192, 2336, 448, 3584] then [151444, 151444, 2399448, 151472, 2417148, 2417148, 151548, 151548, 339048, 1120540, 757272] else
  if r = [265, 642, 580, 1064, 1296, 2114, 2180, 2072, 2336, 448, 3584] then [303948, 4327352, 4327352, 7253236, 7253360, 3179976, 3179976, 2398728, 269992, 934180, 2086852] else
  if r = [265, 642, 580, 1090, 2180, 2072, 1064, 1296, 2336, 448, 3584] then [124048, 5170672, 5170672, 3170976, 3293476, 121464, 182464, 228961, 228961, 1832740, 922868] else
  if r = [273, 1036, 2066, 148, 776, 2084, 2120, 1072, 1344, 2432, 3584] then [604896, 3999232, 4044852, 1349940, 6763504, 4358632, 2202936, 4249076, 6863504, 5184252, 1146676] else
  if r = [273, 146, 641, 770, 1092, 1064, 2084, 2120, 112, 2432, 3584] then [1209236, 1209236, 5252980, 5252980, 2009336, 2009336, 1999336, 1999336, 2231696, 366836, 186836] else
  if r = [273, 656, 1042, 1036, 84, 800, 2072, 1184, 1344, 2432, 3584] then [918236, 4361832, 4371152, 2808676, 918680, 5977384, 7458652, 8730680, 6452528, 4673508, 4608180] else
  if r = [289, 1184, 546, 268, 580, 656, 104, 2096, 1344, 2432, 3584] then [3036360, 4586980, 6743228, 6452528, 3327576, 1087080, 4603652, 5216152, 8431528, 4650528, 5424580] else
  if r = [289, 162, 1092, 584, 145, 274, 532, 1048, 2144, 2432, 3584] then [4314744, 4314744, 2788248, 2788248, 2797948, 2797948, 4325592, 4325592, 1050548, 7901696, 8081792] else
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
end E19Positive.Common22
