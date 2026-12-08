module
public import CoreDeletionCode
public import Neg12
import all Neg12

public section
namespace E19Positive.Common12
open E19Negative.Common12

def words (r : List Nat) : List Nat :=
  if r = [273, 290, 1044, 1064, 324, 392, 592, 672, 1216, 1792] then [152196, 139236, 207364, 183372, 367096, 354784, 224164, 228972, 311436, 1143792] else
  if r = [273, 322, 292, 392, 532, 584, 672, 1072, 2240, 3840] then [379836, 379836, 385792, 385288, 336464, 149172, 301836, 353964, 349172, 1828892] else
  if r = [273, 322, 388, 296, 648, 1104, 560, 1184, 2240, 3840] then [259336, 259336, 210548, 276172, 336836, 224048, 271664, 354336, 208972, 611392] else
  if r = [289, 266, 137, 162, 1044, 580, 336, 536, 1120, 1920] then [193608, 193608, 193548, 193548, 184336, 184336, 186836, 279116, 279308, 874136] else
  if r = [289, 274, 152, 194, 164, 324, 552, 592, 1120, 1920] then [349044, 187088, 223088, 339736, 184236, 367796, 305816, 369732, 366684, 1319440] else
  if r = [289, 322, 268, 400, 548, 584, 1104, 1184, 2240, 3840] then [339316, 354288, 339308, 339332, 339108, 366492, 139336, 354184, 264336, 1208952] else
  if r = [289, 322, 268, 548, 584, 2096, 1104, 1184, 2240, 3840] then [303944, 364044, 366732, 304332, 364336, 339332, 152836, 364332, 340336, 1804580] else
  if r = [289, 322, 268, 548, 656, 584, 1104, 1184, 2240, 3840] then [338472, 364672, 354584, 354608, 339332, 339232, 148992, 364336, 336492, 1610832] else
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
end E19Positive.Common12
