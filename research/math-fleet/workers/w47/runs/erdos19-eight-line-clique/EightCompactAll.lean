import EightCompactPart00
import EightCompactPart01
import EightCompactPart02
import EightCompactPart03
import EightCompactPart04
import EightCompactPart05
import EightCompactPart06
import EightCompactPart07
import EightCompactPart08
import EightCompactPart09
import EightCompactPart10
import EightCompactPart11
import EightCompactPart12
import EightCompactPart13
import EightCompactPart14

namespace Erdos19.EightSearch
namespace Compact

private def slices : List (List (List Nat × List Nat)) := [shard 0,shard 1,shard 2,shard 3,shard 4,shard 5,shard 6,shard 7,shard 8,shard 9,shard 10,shard 11,shard 12,shard 13,shard 14,shard 15,shard 16,shard 17,shard 18,shard 19,shard 20,shard 21,shard 22,shard 23,shard 24,shard 25,shard 26,shard 27,shard 28,shard 29,shard 30,shard 31,shard 32,shard 33,shard 34,shard 35,shard 36,shard 37,shard 38,shard 39,shard 40,shard 41,shard 42,shard 43,shard 44,shard 45,shard 46,shard 47,shard 48,shard 49,shard 50,shard 51,shard 52,shard 53,shard 54,shard 55,shard 56]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slices_cover : slices.flatten=viableBases := by decide +kernel

private theorem flatten_all {α : Type} (rows : List (List α)) (p : α → Bool) :
    rows.flatten.all p=rows.all (fun xs => xs.all p) := by
  induction rows with
  | nil => rfl
  | cons r rs ih => simp only [List.flatten_cons,List.all_append,List.all_cons,ih]

set_option maxRecDepth 10000 in
theorem all_checked : viableBases.all baseGood=true := by
  rw [←slices_cover,flatten_all]
  simp only [slices,List.all_cons,List.all_nil,check0,check1,check2,check3,check4,check5,check6,check7,check8,check9,check10,check11,check12,check13,check14,check15,check16,check17,check18,check19,check20,check21,check22,check23,check24,check25,check26,check27,check28,check29,check30,check31,check32,check33,check34,check35,check36,check37,check38,check39,check40,check41,check42,check43,check44,check45,check46,check47,check48,check49,check50,check51,check52,check53,check54,check55,check56,Bool.true_and]

end Compact

/-- The exact key dictionary reconstructs a valid catalogue witness for every
admissible marked input, with no per-input permutation table. -/
theorem every_eighth_form_classified (core counts : List Nat) (viable : (core,counts)∈viableBases)
    (form : List Nat) (visited : form∈eightForms core counts) :
    ∃ idx masks order,catalogue[idx]?=some masks ∧ order.Perm (List.range 8) ∧
      (modelColumns masks order).Perm form := by
  have b:=List.all_eq_true.mp Compact.all_checked (core,counts) viable
  exact Compact.form_sound (List.all_eq_true.mp b form visited)

#print axioms every_eighth_form_classified
end Erdos19.EightSearch
