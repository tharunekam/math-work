module
public import CoreDeletionCode
public import Neg27
import all Neg27

public section
namespace E19Positive.Common27
open E19Negative.Common27

def words (r : List Nat) : List Nat :=
  if r = [769, 522, 276, 2082, 2116, 296, 592, 672, 1344, 2432, 3584] then [2157324, 6049916, 1372116, 6442620, 3322620, 1148896, 4210476, 6793960, 6794460, 5411940, 5722460] else
  if r = [769, 560, 1282, 644, 1044, 1160, 296, 336, 1120, 2432, 3584] then [8482700, 6857376, 3878452, 3786128, 5381780, 5822280, 1885792, 1806032, 7001780, 7013376, 9557128] else
  if r = [81, 1168, 770, 532, 648, 2072, 608, 304, 1344, 2432, 3584] then [1031056, 6772404, 6454904, 3312128, 1343408, 6774504, 6462004, 1092780, 8026284, 4092608, 6715908] else
  if r = [97, 2082, 44, 84, 2120, 1168, 784, 672, 1344, 2432, 3584] then [2339008, 8214048, 4311696, 4311816, 8991736, 6419236, 6419236, 6781608, 6706732, 1320240, 1320240] else
  if r = [97, 2306, 1060, 584, 772, 1288, 2128, 2208, 304, 448, 3584] then [7692000, 4371632, 305956, 1218456, 5250224, 5250224, 5238096, 7190996, 276409, 276409, 2326912] else
  if r = [97, 546, 580, 1096, 648, 2128, 784, 1184, 2336, 448, 3584] then [184084, 186684, 4768548, 5978028, 1295540, 6045528, 1359040, 7066772, 7060772, 1167680, 1154176] else
  if r = [97, 74, 50, 1156, 772, 2088, 2128, 672, 1344, 2432, 3584] then [2339180, 4311836, 4311836, 6659992, 6659992, 6646492, 6646492, 6724492, 6736972, 584240, 584240] else
  if r = [97, 800, 162, 580, 2308, 648, 1296, 1064, 2096, 448, 3584] then [2624120, 3999792, 2562304, 6827704, 6586202, 4436852, 5832301, 8324053, 8324053, 6788728, 3648577] else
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
end E19Positive.Common27
