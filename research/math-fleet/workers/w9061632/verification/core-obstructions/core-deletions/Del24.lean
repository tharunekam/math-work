module
public import CoreDeletionCode
public import Neg24
import all Neg24

public section
namespace E19Positive.Common24
open E19Negative.Common24

def words (r : List Nat) : List Nat :=
  if r = [49, 146, 644, 552, 2084, 1160, 2128, 1296, 1120, 2432, 3584] then [1010240, 1010220, 6812748, 6812744, 5328364, 5316172, 3469196, 3469196, 2308680, 2308476, 9641680] else
  if r = [49, 2066, 100, 88, 2088, 1168, 800, 704, 1344, 2432, 3584] then [6733816, 9156492, 4656792, 4656696, 9156736, 8831444, 8081988, 9094236, 9094236, 3758196, 3758196] else
  if r = [49, 2066, 2060, 292, 1064, 1168, 784, 1344, 2144, 2432, 3584] then [2233172, 670762, 9018988, 1357980, 6040480, 2782744, 4344744, 6784852, 6970048, 4634852, 4661352] else
  if r = [521, 518, 74, 131, 268, 2192, 1296, 1184, 2336, 448, 3584] then [366448, 366448, 9643792, 7253236, 7375736, 756336, 756336, 756336, 756336, 1831336, 1820220] else
  if r = [529, 1216, 546, 644, 152, 584, 1312, 336, 2144, 2432, 3584] then [6466800, 2137992, 4576200, 5738600, 1804784, 4652900, 6080356, 1400284, 7539600, 5627456, 3349004] else
  if r = [529, 546, 276, 296, 580, 648, 2128, 1184, 1344, 2432, 3584] then [4356444, 4368964, 1694764, 1745772, 2170220, 2807904, 3564564, 3728172, 3096392, 2809592, 7016392] else
  if r = [529, 704, 82, 2068, 776, 1048, 176, 2144, 1344, 2432, 3584] then [9168940, 5107388, 1079332, 5225576, 3727528, 6981952, 1780132, 4286680, 5514580, 5146680, 8872528] else
  if r = [545, 2114, 1092, 776, 656, 1058, 2084, 168, 304, 448, 3584] then [4175548, 2139960, 2139960, 6612612, 6612612, 6223360, 6223360, 1227856, 1227856, 7692100, 4371652] else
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
end E19Positive.Common24
