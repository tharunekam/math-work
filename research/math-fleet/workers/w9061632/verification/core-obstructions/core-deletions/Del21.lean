module
public import CoreDeletionCode
public import Neg21
import all Neg21

public section
namespace E19Positive.Common21
open E19Negative.Common21

def words (r : List Nat) : List Nat :=
  if r = [2065, 194, 1092, 644, 584, 1160, 176, 336, 2144, 2432, 3584] then [621680, 4368508, 4211956, 5122456, 4212256, 5124456, 701652, 1321452, 1321452, 1514152, 9168400] else
  if r = [2065, 2114, 2060, 276, 536, 112, 800, 704, 1344, 2432, 3584] then [9159160, 6570772, 8081732, 1519232, 6081732, 2306492, 6963980, 2795240, 4357240, 3784852, 3473852] else
  if r = [2081, 2114, 2060, 164, 200, 1072, 592, 800, 1344, 2432, 3584] then [4349648, 4544448, 6732976, 1355732, 1295736, 4204608, 4266616, 4598228, 4597240, 1819336, 689736] else
  if r = [2113, 262, 138, 1042, 546, 196, 328, 592, 1120, 2432, 3584] then [3839180, 6343052, 6343052, 3487612, 3487612, 9250736, 9250736, 7477776, 7477776, 8274028, 9547588] else
  if r = [2113, 584, 194, 84, 2088, 140, 1168, 672, 1344, 2432, 3584] then [5751480, 6242632, 2257352, 2309152, 1395384, 4581180, 8098676, 4543680, 2259152, 3759152, 3100508] else
  if r = [2113, 656, 194, 140, 2068, 88, 1184, 608, 1344, 2432, 3584] then [9038980, 3346180, 4636100, 3015400, 1304884, 4230556, 3102400, 4206056, 6872900, 3790400, 4663008] else
  if r = [2113, 70, 2082, 164, 1160, 656, 584, 1104, 352, 2432, 3584] then [9110764, 2095992, 8064672, 6521320, 2884960, 2884960, 6107696, 6107696, 1538676, 7513892, 6225236] else
  if r = [25, 532, 552, 2114, 1154, 259, 268, 304, 1344, 2432, 3584] then [4370580, 931836, 931836, 1813988, 1813988, 1346464, 1346492, 1346492, 3299728, 3299728, 9157728] else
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
end E19Positive.Common21
