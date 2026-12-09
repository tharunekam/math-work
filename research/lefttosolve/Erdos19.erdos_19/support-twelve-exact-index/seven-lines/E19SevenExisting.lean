import E19Packed

/-! Bind the independently generated support-twelve rank-seven point-column
census to the previously verified W18 coloring certificate at its exact indices. -/
namespace E19SevenExisting
open E19Packed

def independentModels : List (List Nat) := [
  [19,1092,644,592,1176,2272,3840],
  [1027,1092,2068,592,1176,2272,3840],
  [11,648,592,1168,2076,2272,3840],
  [49,194,324,584,1104,2144,3968],
  [161,194,324,584,1104,2144,3968],
  [35,304,592,1168,2076,2272,3840],
  [19,2068,1092,644,1176,2272,3840],
  [7,2068,304,592,1176,2272,3840],
  [131,644,2068,1092,1176,2272,3840],
  [35,2068,304,592,1176,2272,3840],
  [2051,2068,304,592,1176,2272,3840],
  [259,2068,1092,592,1176,2272,3840],
  [11,2068,1092,592,1176,2272,3840],
  [131,2068,1092,592,1176,2272,3840],
  [7,1096,648,1168,2076,2272,3840],
  [2051,648,592,1168,2076,2272,3840],
  [7,1064,584,560,1104,2144,3968],
  [7,1096,648,592,1168,2272,3840],
  [7,2072,648,592,1168,2272,3840],
  [7,328,304,592,1176,2272,3840],
  [2051,304,592,1168,2076,2272,3840],
  [11,2068,1092,644,1176,2272,3840],
  [131,2068,304,592,1176,2272,3840],
  [11,304,592,1168,2076,2272,3840],
  [11,2068,304,592,1176,2272,3840],
  [7,2072,304,592,1168,2272,3840],
  [7,2068,1092,592,1176,2272,3840],
  [19,2068,1092,592,1176,2272,3840],
  [11,1096,648,1168,2076,2272,3840],
  [73,49,42,82,156,2272,3840],
  [137,81,74,146,2076,2272,3840],
  [81,74,2057,2066,156,2272,3840],
  [69,41,2084,2120,142,240,3840],
  [69,41,38,74,140,240,3840],
  [37,25,22,42,76,112,3968],
  [131,73,42,82,156,2272,3840],
  [131,81,74,2066,156,2272,3840],
  [2051,81,74,146,2076,2272,3840],
  [69,41,2177,2120,142,240,3840],
  [2065,641,592,1168,30,2272,3840],
  [131,2057,74,2066,156,2272,3840],
  [19,37,73,2177,142,240,3840],
  [131,38,74,2066,156,2272,3840],
  [2051,38,74,146,2076,2272,3840],
  [19,304,592,1168,2076,2272,3840],
  [7,2068,1092,644,1176,2272,3840],
  [19,2068,304,592,1176,2272,3840],
  [2065,304,592,1168,30,2272,3840]
]

def lookupIndices : List Nat := [33,32,21,48,47,18,29,44,28,41,39,34,37,35,22,19,46,23,3,45,15,30,40,17,43,10,38,36,20,26,24,25,27,2,1,7,6,4,8,9,5,14,12,11,16,31,42,13]
def selected : List (List Nat × Nat) := lookupIndices.filterMap fun n => sixSeven[n]?

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem exact_ordered_models : selected.map Prod.fst = independentModels := by decide +kernel

theorem exact_size : independentModels.length = 48 := by decide +kernel

theorem old_table_members : selected.all (fun r => sixSeven.contains r) = true := by decide +kernel

theorem old_sevens_exhausted :
    sixSeven.all (fun r => decide (r.1.length ≠ 7) || selected.contains r) = true := by
  decide +kernel

theorem certified : selected.all (good 12) = true := by
  apply List.all_eq_true.mpr
  intro row member
  exact List.all_eq_true.mp sixSeven_checked row
    (List.contains_iff_mem.mp (List.all_eq_true.mp old_table_members row member))

theorem table_for (masks : List Nat) (h : masks ∈ independentModels) :
    ∃ code : Nat, good 12 (masks,code) = true := by
  rw [← exact_ordered_models] at h
  obtain ⟨⟨m,code⟩,member,hm⟩ := List.mem_map.mp h
  change m = masks at hm
  subst m
  exact ⟨code, List.all_eq_true.mp certified (masks,code) member⟩

#print axioms exact_ordered_models
#print axioms exact_size
#print axioms old_table_members
#print axioms old_sevens_exhausted
#print axioms certified
#print axioms table_for

end E19SevenExisting
