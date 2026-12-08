module
public import CoreDeletionCode
public import Neg17
import all Neg17

public section
namespace E19Positive.Common17
open E19Negative.Common17

def words (r : List Nat) : List Nat :=
  if r = [1027, 2054, 546, 580, 328, 208, 1160, 1296, 1120, 2432, 3584] then [2023948, 5896664, 6815384, 6815404, 931582, 931582, 3557228, 3557228, 1356608, 2319852, 366736] else
  if r = [1029, 521, 194, 2051, 532, 1048, 176, 336, 2144, 2432, 3584] then [1345924, 1345924, 1767048, 4350748, 6781972, 6781972, 1341492, 1341492, 4565748, 4565748, 9073196] else
  if r = [1029, 704, 70, 1296, 140, 548, 328, 2128, 1120, 2432, 3584] then [9254020, 7864936, 5602628, 8420900, 5905832, 9254476, 4434300, 9135300, 6467400, 8119056, 3483152] else
  if r = [1033, 2072, 1154, 2116, 148, 168, 1072, 704, 1344, 2432, 3584] then [4268408, 9162128, 4364704, 3101128, 1403288, 1400164, 6217660, 4639128, 3491504, 5576628, 6616504] else
  if r = [1089, 1284, 578, 1042, 296, 2060, 1160, 336, 2144, 2432, 3584] then [4358420, 2752992, 6662352, 4358476, 561736, 4030480, 2764952, 1681808, 5186128, 4525480, 5967352] else
  if r = [1089, 584, 194, 1036, 644, 152, 1312, 336, 2144, 2432, 3584] then [2308480, 8084180, 3455952, 4177904, 4177480, 6084080, 2261152, 2264152, 8182176, 7669676, 1746528] else
  if r = [1089, 672, 98, 2116, 584, 1160, 1072, 2192, 2336, 448, 3584] then [7217380, 4748040, 217356, 6788700, 8473852, 3355652, 279608, 3342400, 7179300, 1842756, 1731056] else
  if r = [1153, 44, 138, 1044, 262, 536, 800, 704, 1344, 2432, 3584] then [9157628, 6732884, 5594720, 8845220, 3758172, 8258272, 9094040, 3291264, 6411264, 6411264, 6728764] else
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
end E19Positive.Common17
