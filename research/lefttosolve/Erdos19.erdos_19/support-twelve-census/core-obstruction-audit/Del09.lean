module
public import CoreDeletionCode
public import Neg09
import all Neg09

public section
namespace E19Positive.Common09
open E19Negative.Common09

def words (r : List Nat) : List Nat :=
  if r = [145, 194, 164, 546, 276, 1048, 296, 592, 1120, 1920] then [123964, 213484, 254988, 154816, 134336, 337288, 186792, 271788, 186816, 464136] else
  if r = [145, 386, 140, 84, 328, 2096, 608, 1184, 2240, 3840] then [1196472, 1589048, 1616732, 1201488, 1586492, 1617684, 465336, 463992, 1616336, 304196] else
  if r = [145, 386, 1044, 1096, 292, 648, 112, 1184, 2240, 3840] then [631192, 1262182, 1652064, 640436, 874792, 867923, 715336, 449636, 858532, 1216461] else
  if r = [145, 642, 1036, 52, 392, 1104, 608, 1184, 2240, 3840] then [714172, 1341448, 874292, 874292, 1804182, 1804784, 633096, 908652, 834332, 1196661] else
  if r = [161, 138, 148, 290, 548, 1048, 328, 592, 1120, 1920] then [366548, 134108, 121808, 139292, 151832, 349116, 224316, 224836, 152808, 364676] else
  if r = [161, 146, 276, 290, 196, 328, 552, 592, 1120, 1920] then [279316, 216836, 139332, 348992, 338992, 186736, 303964, 303992, 349184, 1393866] else
  if r = [162, 289, 137, 322, 148, 524, 280, 592, 1120, 1920] then [115488, 368292, 368292, 340288, 340308, 349836, 342336, 342336, 186816, 1810305] else
  if r = [193, 38, 74, 324, 1048, 168, 304, 592, 1120, 1920] then [1614684, 807488, 849836, 1585443, 1241472, 1216464, 464162, 1208944, 1333889, 259044] else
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
end E19Positive.Common09
