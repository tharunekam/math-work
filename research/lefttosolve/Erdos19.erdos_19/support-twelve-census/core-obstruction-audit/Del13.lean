module
public import CoreDeletionCode
public import Neg13
import all Neg13

public section
namespace E19Positive.Common13
open E19Negative.Common13

def words (r : List Nat) : List Nat :=
  if r = [289, 322, 280, 388, 2084, 1096, 592, 1184, 2240, 3840] then [124332, 279288, 124336, 264332, 186684, 223992, 208992, 229184, 224336, 848952] else
  if r = [289, 322, 548, 392, 1096, 2096, 592, 1184, 2240, 3840] then [151584, 254948, 121836, 273108, 136236, 336608, 184232, 271608, 187336, 461576] else
  if r = [289, 322, 580, 552, 392, 656, 1104, 1184, 2240, 3840] then [216816, 279336, 348988, 151736, 339164, 264308, 229048, 301684, 354608, 1394134] else
  if r = [289, 386, 268, 336, 548, 584, 656, 1184, 2240, 3840] then [364332, 354548, 364336, 367732, 354108, 366732, 301836, 366464, 364336, 1293952] else
  if r = [289, 546, 580, 388, 328, 656, 2088, 1072, 2240, 3840] then [301608, 301548, 382316, 383308, 385832, 386036, 386536, 355296, 311536, 1929505] else
  if r = [321, 74, 134, 100, 2096, 392, 656, 1184, 2240, 3840] then [811736, 1589096, 1216472, 1616492, 841448, 1598972, 1208992, 1613942, 908816, 304041] else
  if r = [321, 134, 74, 84, 392, 656, 608, 1184, 2240, 3840] then [854232, 1238992, 1616596, 1613972, 1599108, 1605556, 853988, 849196, 1019336, 336684] else
  if r = [321, 386, 140, 84, 104, 2096, 656, 1184, 2240, 3840] then [1208944, 1586543, 1616832, 1589236, 1614236, 854308, 1604332, 1605832, 1256464, 208421] else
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
end E19Positive.Common13
