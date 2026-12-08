module
public import CoreDeletionCode
public import Neg23
import all Neg23

public section
namespace E19Positive.Common23
open E19Negative.Common23

def words (r : List Nat) : List Nat :=
  if r = [289, 2120, 770, 2084, 524, 280, 592, 672, 1344, 2432, 3584] then [1165956, 6976128, 4682700, 3023004, 6049908, 1374280, 4291032, 3349004, 6476128, 7775876, 5598628] else
  if r = [289, 38, 522, 268, 56, 784, 2144, 1184, 1344, 2432, 3584] then [9095144, 1394740, 1832920, 1832320, 934180, 1833940, 1820860, 1820860, 757360, 757360, 6982640] else
  if r = [289, 546, 772, 280, 584, 656, 2144, 1184, 1344, 2432, 3584] then [1833384, 6318988, 9156664, 759180, 2233676, 3196176, 6723648, 6413648, 6196652, 6014152, 6971160] else
  if r = [321, 2054, 290, 196, 1096, 776, 592, 1296, 2144, 2432, 3584] then [4368938, 620240, 695860, 1294860, 2173596, 2748596, 2178596, 2798596, 1395860, 1526160, 4661200] else
  if r = [41, 648, 74, 2060, 280, 2128, 1184, 608, 1344, 2432, 3584] then [6763040, 8719164, 4634704, 8620804, 5495804, 8259176, 6595904, 9095204, 6783952, 3346528, 3345528] else
  if r = [41, 776, 1058, 1156, 2060, 152, 608, 304, 1344, 2432, 3584] then [6780760, 6046152, 8474004, 9168252, 3308004, 5198004, 8479404, 3357576, 6479876, 8483376, 8744452] else
  if r = [41, 800, 1154, 656, 2084, 328, 1036, 1296, 1120, 2432, 3584] then [3372612, 6033324, 6814604, 5895984, 6811780, 1451780, 6823004, 4386827, 6760504, 6043232, 4777451] else
  if r = [49, 1154, 644, 530, 1060, 296, 336, 2072, 2144, 2432, 3584] then [2231892, 6733172, 6733172, 6295976, 6418476, 1295860, 1357360, 4056332, 4056332, 620240, 1832740] else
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
end E19Positive.Common23
