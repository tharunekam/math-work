module
public import CoreDeletionCode
public import Neg05
import all Neg05

public section
namespace E19Positive.Common05
open E19Negative.Common05

def words (r : List Nat) : List Nat :=
  if r = [69, 134, 1096, 392, 336, 656, 608, 1184, 2240, 3840] then [1614164, 1604084, 1616696, 1614184, 1589196, 1617784, 1617696, 1616684, 1345148, 349044] else
  if r = [69, 274, 194, 28, 292, 168, 328, 592, 1120, 1920] then [612292, 924792, 1346448, 1393288, 1829544, 1032492, 1347388, 1804162, 1802181, 1802181] else
  if r = [69, 386, 140, 1096, 336, 608, 656, 1184, 2240, 3840] then [1209044, 1614164, 1201488, 1614236, 809196, 842684, 1604584, 1604044, 1256964, 354044] else
  if r = [73, 42, 164, 194, 324, 1048, 304, 592, 1120, 1920] then [834292, 1216488, 809332, 1614096, 464108, 1613964, 848992, 1616684, 1341308, 339236] else
  if r = [73, 49, 1034, 1044, 322, 548, 296, 592, 1120, 1920] then [461696, 436736, 802488, 802992, 461608, 436816, 1202792, 1202688, 405436, 296436] else
  if r = [73, 82, 100, 131, 261, 518, 152, 296, 560, 960] then [339936, 152936, 140336, 364292, 339332, 151836, 233292, 232332, 224836, 369680] else
  if r = [73, 529, 522, 146, 28, 196, 168, 336, 608, 896] then [451392, 1816052, 1816052, 138960, 451336, 1814652, 1814652, 1814632, 694460, 694460] else
  if r = [73, 1041, 1034, 290, 324, 548, 56, 592, 1120, 1920] then [427448, 1586544, 1586544, 811792, 443464, 452836, 451736, 1232172, 92792, 263472] else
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
end E19Positive.Common05
