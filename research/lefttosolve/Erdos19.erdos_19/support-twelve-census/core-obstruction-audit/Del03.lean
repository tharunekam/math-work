module
public import CoreDeletionCode
public import Neg03
import all Neg03

public section
namespace E19Positive.Common03
open E19Negative.Common03

def words (r : List Nat) : List Nat :=
  if r = [35, 44, 1033, 1042, 196, 176, 328, 592, 1120, 1920] then [464696, 464696, 1613444, 464684, 1241548, 1241544, 1239048, 461808, 751508, 149308] else
  if r = [37, 42, 1033, 1042, 196, 176, 328, 592, 1120, 1920] then [464696, 464696, 1613444, 1242108, 464183, 1241542, 1239048, 446683, 751508, 366683] else
  if r = [37, 42, 1042, 1036, 196, 176, 328, 592, 1120, 1920] then [452836, 843332, 1605184, 1613444, 461682, 1588963, 1238948, 1238988, 1141332, 366583] else
  if r = [37, 67, 42, 196, 1048, 176, 328, 592, 1120, 1920] then [1597964, 1613444, 1605172, 1589664, 855164, 849236, 1614108, 1602048, 1739392, 369684] else
  if r = [37, 70, 1034, 1044, 200, 176, 296, 592, 1120, 1920] then [858292, 857332, 1619684, 1620196, 1238988, 436682, 1616463, 1614044, 1081332, 301583] else
  if r = [41, 38, 1029, 322, 76, 1048, 304, 592, 1120, 1920] then [1616544, 1616544, 1613948, 1604332, 1239048, 464732, 463444, 1618336, 1800332, 338492] else
  if r = [49, 42, 73, 164, 194, 324, 1048, 592, 1120, 1920] then [848988, 812288, 1202792, 434164, 464696, 1216836, 841696, 467808, 1775636, 310792] else
  if r = [67, 37, 162, 324, 200, 304, 552, 592, 1120, 1920] then [1241448, 1216488, 1599164, 1586672, 841836, 841832, 855172, 855164, 1831892, 187336] else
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
end E19Positive.Common03
