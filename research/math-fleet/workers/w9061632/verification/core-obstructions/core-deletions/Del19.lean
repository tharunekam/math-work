module
public import CoreDeletionCode
public import Neg19
import all Neg19

public section
namespace E19Positive.Common19
open E19Negative.Common19

def words (r : List Nat) : List Nat :=
  if r = [137, 2120, 522, 644, 1064, 784, 208, 608, 1344, 2432, 3584] then [2192492, 7463272, 3006128, 7603676, 5444476, 5727576, 1390180, 4596652, 6468152, 6702680, 9159152] else
  if r = [145, 1042, 1060, 200, 532, 280, 2144, 672, 1344, 2432, 3584] then [2744988, 4308948, 4046176, 1046680, 4309108, 2746816, 6667480, 4368580, 2811076, 6717276, 6087080] else
  if r = [145, 530, 196, 584, 276, 1048, 2096, 672, 1344, 2432, 3584] then [773816, 2334836, 6038728, 1352740, 3450436, 6575332, 5463780, 613092, 670980, 7567752, 7572560] else
  if r = [145, 800, 2066, 164, 1064, 276, 536, 1104, 2144, 2432, 3584] then [5223600, 6436352, 3448404, 6755504, 6788628, 3189936, 6268564, 4559004, 721212, 9073184, 9344056] else
  if r = [161, 194, 548, 1092, 648, 1168, 2088, 2128, 352, 2432, 3584] then [4546652, 4659132, 2320508, 2309016, 2824740, 2862428, 1146528, 1153940, 6659748, 9588780, 6670480] else
  if r = [193, 1184, 290, 1036, 656, 100, 552, 2096, 1344, 2432, 3584] then [6443120, 5972442, 3354104, 6743703, 6476203, 4599302, 6743703, 6743703, 8386602, 3006103, 3489054] else
  if r = [193, 1284, 70, 1168, 2060, 548, 584, 336, 1120, 2432, 3584] then [4424860, 5221392, 4409204, 8408404, 5904956, 3701700, 7560300, 5619800, 6420528, 8072184, 9211400] else
  if r = [193, 1288, 74, 152, 580, 552, 2060, 336, 1120, 2432, 3584] then [8479480, 1932652, 3870028, 8414404, 4670900, 3867900, 3790400, 8491152, 4590904, 1397884, 1870256] else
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
end E19Positive.Common19
