module
public import CoreDeletionCode
public import Neg16
import all Neg16

public section
namespace E19Positive.Common16
open E19Negative.Common16

def words (r : List Nat) : List Nat :=
  if r = [577, 134, 74, 100, 392, 336, 656, 1184, 2240, 3840] then [842672, 1588492, 1614672, 1617696, 1617856, 464232, 464044, 1614332, 1519180, 349184] else
  if r = [577, 386, 276, 548, 328, 648, 1104, 1184, 2240, 3840] then [349041, 339681, 223068, 187068, 269822, 257214, 364912, 369612, 148068, 800568] else
  if r = [641, 322, 76, 148, 392, 1104, 608, 1184, 2240, 3840] then [1216492, 1201832, 811808, 833944, 1616616, 1613712, 832244, 855556, 1343964, 120924] else
  if r = [641, 386, 524, 276, 328, 608, 1104, 1184, 2240, 3840] then [338992, 354048, 139164, 229308, 364336, 301657, 304336, 304236, 366836, 1144305] else
  if r = [1089, 642, 140, 84, 328, 400, 608, 1184, 2240, 3840] then [1238492, 1201472, 848068, 812068, 1589612, 1614912, 833696, 838484, 800568, 186544] else
  if r = [2057, 74, 2066, 2084, 1092, 152, 112, 1184, 2240, 3840] then [458464, 1213664, 1244672, 1202184, 1586672, 1245184, 1607316, 1607292, 1525132, 265336] else
  if r = [2081, 1090, 644, 2072, 328, 400, 608, 1184, 2240, 3840] then [433499, 445599, 434099, 445499, 433499, 445999, 446737, 451697, 176843, 176843] else
  if r = [2113, 1154, 2060, 1044, 1064, 2096, 704, 1344, 2432, 3584] then [231056, 355536, 263712, 140212, 140212, 265412, 186548, 274784, 279596, 452012] else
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
end E19Positive.Common16
