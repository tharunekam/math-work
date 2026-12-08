module
public import CoreDeletionCode
public import Neg15
import all Neg15

public section
namespace E19Positive.Common15
open E19Negative.Common15

def words (r : List Nat) : List Nat :=
  if r = [515, 261, 266, 524, 400, 608, 1104, 1184, 2240, 3840] then [366492, 366492, 366492, 366492, 366732, 366836, 366836, 366836, 366836, 1344336] else
  if r = [517, 322, 584, 292, 1044, 392, 656, 1184, 2240, 3840] then [366492, 364292, 364043, 349308, 354316, 348962, 368292, 368292, 336472, 1345820] else
  if r = [521, 273, 1034, 1044, 546, 324, 296, 592, 1120, 1920] then [149196, 124236, 177488, 177992, 149108, 124316, 265292, 265188, 296436, 405436] else
  if r = [521, 546, 145, 322, 140, 292, 592, 1048, 1120, 1920] then [207488, 271448, 258108, 134116, 269988, 207492, 364236, 352908, 357716, 559836] else
  if r = [521, 578, 140, 548, 56, 1104, 656, 1184, 2240, 3840] then [1814196, 1111836, 736464, 1829236, 659164, 1283972, 1111316, 1802936, 1333372, 1492784] else
  if r = [529, 578, 548, 648, 1044, 1096, 1184, 2096, 2240, 3840] then [364336, 224836, 339292, 152788, 258964, 134172, 301836, 353964, 349172, 1828892] else
  if r = [545, 321, 290, 524, 138, 148, 280, 592, 1120, 1920] then [115348, 368532, 340188, 355808, 337292, 365336, 357316, 358292, 264736, 1264660] else
  if r = [545, 578, 388, 304, 328, 648, 1104, 1184, 2240, 3840] then [187068, 336462, 339732, 223092, 264108, 120223, 364564, 369936, 207723, 847092] else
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
end E19Positive.Common15
