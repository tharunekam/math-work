module
public import CoreDeletionCode
public import Neg11
import all Neg11

public section
namespace E19Positive.Common11
open E19Negative.Common11

def words (r : List Nat) : List Nat :=
  if r = [259, 161, 292, 146, 522, 196, 328, 592, 1120, 1920] then [366492, 364292, 364292, 349308, 366836, 337336, 340308, 349836, 349116, 1815305] else
  if r = [259, 304, 74, 134, 324, 392, 656, 1184, 2240, 3840] then [931696, 619172, 619164, 619164, 756472, 222592, 1344872, 1344872, 1814736, 1517108] else
  if r = [261, 97, 70, 88, 522, 146, 164, 296, 560, 960] then [224788, 149808, 185492, 363964, 366584, 354184, 310836, 134164, 139164, 1294028] else
  if r = [261, 322, 296, 400, 548, 584, 1104, 1184, 2240, 3840] then [336836, 364683, 339308, 367683, 339084, 353964, 151664, 354184, 339164, 1196528] else
  if r = [261, 386, 296, 336, 548, 584, 656, 1184, 2240, 3840] then [364332, 364683, 364336, 367683, 354084, 366684, 139164, 366464, 264164, 1744028] else
  if r = [265, 145, 522, 532, 290, 196, 168, 336, 608, 896] then [149196, 124236, 177488, 177992, 149108, 124316, 265292, 265188, 296436, 405436] else
  if r = [265, 322, 388, 304, 1096, 656, 608, 1184, 2240, 3840] then [271832, 259336, 271836, 121836, 224044, 264184, 279164, 349184, 216464, 808404] else
  if r = [265, 386, 580, 336, 552, 1036, 656, 1184, 2240, 3840] then [363712, 339681, 368332, 367083, 355908, 365436, 339161, 373408, 279332, 1810905] else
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
end E19Positive.Common11
