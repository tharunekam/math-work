import Resolution

namespace Erdos142Interval90.FifteenReflectedPairs
open Erdos142Interval90.Resolution

-- Physical coordinates in this file are numbered 0 through 89.
def sites : List Nat := [27, 28, 29, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44]
def bank : Array (Nat × Nat) := #[(37, 1), (38, 1), (39, 1), (40, 1), (41, 1), (45, 1), (46, 1), (47, 1), (48, 1), (49, 1), (50, 1), (51, 1), (32, 2), (34, 2), (36, 2), (38, 2), (39, 2), (40, 2), (41, 2), (42, 2), (43, 2), (45, 2), (47, 2), (49, 2), (51, 2), (29, 3), (34, 3), (35, 3), (36, 3), (38, 3), (39, 3), (41, 3), (42, 3), (44, 3), (46, 3), (51, 3), (28, 4), (34, 4), (35, 4), (36, 4), (37, 4), (38, 4), (39, 4), (40, 4), (41, 4), (42, 4), (43, 4), (45, 4), (49, 4), (27, 5), (29, 5), (34, 5), (35, 5), (36, 5), (38, 5), (39, 5), (40, 5), (47, 5), (28, 6), (29, 6), (32, 6), (34, 6), (37, 6), (39, 6), (42, 6), (43, 6), (28, 7), (32, 7), (36, 7), (39, 7), (40, 7), (28, 8), (37, 8), (27, 9), (34, 9), (35, 9), (32, 10), (27, 11), (29, 11)]
def rowAt (i : Nat) := bank[i]?.getD (0, 0)
def positions (r : Nat × Nat) := [r.1, r.1+r.2, r.1+2*r.2, r.1+3*r.2]
def foldSite (p : Nat) := if p < 45 then p else 89-p
def blocker (p : Nat) := if p < 45 then 2*p else 2*(89-p)+1
def selected (v : Nat → Bool) (p : Nat) : Prop :=
  v (blocker p / 2) ≠ decide (blocker p % 2 = 1)
def input (i : Nat) : Clause := encode ((positions (rowAt i)).map blocker)
def links : Array (List Nat) := #[[39, 33], [79, 0], [80, 43], [81, 29], [82, 15], [75, 64], [84, 78], [85, 49], [86, 24], [87, 39], [88, 26], [89, 43], [90, 4], [91, 17], [71, 74], [93, 26], [94, 46], [95, 53], [96, 39], [67, 24], [98, 50], [99, 69], [100, 42], [101, 33], [97, 102], [92, 103], [83, 104], [2, 30], [3, 54], [107, 37], [108, 56], [106, 109], [110, 14], [0, 57], [112, 36], [113, 70], [114, 73], [115, 38], [116, 5], [117, 1], [118, 56], [119, 13], [5, 54], [121, 1], [18, 54], [123, 58], [124, 70], [125, 52], [126, 56], [122, 127], [120, 128], [111, 129], [58, 72], [131, 61], [132, 56], [133, 2], [134, 53], [135, 3], [136, 32], [5, 53], [138, 38], [139, 70], [140, 36], [141, 63], [70, 36], [143, 35], [144, 78], [145, 73], [146, 52], [142, 147], [42, 67], [149, 63], [11, 26], [151, 58], [152, 70], [153, 52], [154, 56], [150, 155], [148, 156], [137, 157], [130, 158], [105, 159], [51, 65], [161, 19], [162, 27], [163, 66], [164, 55], [41, 68], [166, 60], [165, 167], [66, 48], [169, 25], [170, 77], [171, 75], [172, 55], [4, 54], [174, 45], [175, 66], [176, 48], [177, 60], [173, 178], [168, 179], [6, 38], [181, 55], [182, 7], [183, 29], [180, 184], [19, 53], [186, 65], [187, 51], [188, 66], [189, 55], [4, 53], [191, 8], [190, 192], [169, 49], [194, 75], [195, 45], [196, 4], [197, 8], [198, 10], [199, 51], [200, 23], [193, 201], [6, 53], [203, 38], [204, 55], [8, 31], [205, 206], [207, 22], [202, 208], [185, 209], [62, 76], [211, 73], [212, 66], [213, 65], [214, 12], [215, 68], [216, 41], [217, 28], [41, 67], [219, 54], [220, 44], [221, 47], [218, 222], [73, 59], [224, 77], [225, 57], [226, 12], [227, 34], [228, 40], [229, 44], [230, 6], [231, 20], [223, 232], [40, 9], [234, 16], [235, 53], [236, 44], [237, 32], [238, 21], [233, 239], [210, 240], [160, 241]]
def antecedents (i : Nat) := links[i]?.getD []

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem terminal :
    lookup bank.size input (build bank.size input antecedents 164) 242 = (0, 0) := by
  decide +kernel

private theorem geometry : ∀ i : Fin bank.size, 0 < (rowAt i.val).2 ∧
    (rowAt i.val).1 + 3*(rowAt i.val).2 < 90 ∧
    (positions (rowAt i.val)).all (fun p => decide (p < 90 ∧ foldSite p ∈ sites)) = true := by
  decide +kernel

theorem every_orientation (v : Nat → Bool) :
    ∃ i, i < bank.size ∧ ∀ p ∈ positions (rowAt i), selected v p := by
  classical
  by_contra unavailable
  apply contradiction (v := v) (n := bank.size) (source := input)
    (parents := antecedents) (k := 164) (j := 242) ?_ terminal
  intro i hi
  have missing : ∃ p ∈ positions (rowAt i),
      v (blocker p / 2) = decide (blocker p % 2 = 1) := by
    by_contra absent
    apply unavailable
    refine ⟨i, hi, ?_⟩
    intro p hp same
    exact absent ⟨p, hp, same⟩
  obtain ⟨p, hp, value⟩ := missing
  exact encode_sat v (List.mem_map.mpr ⟨p, hp, rfl⟩) value

private theorem transfer (s : Nat → Bool) (paired : ∀ i ∈ sites, s (89-i) = !(s i))
    {p : Nat} (inside : p < 90) (member : foldSite p ∈ sites) (sel : selected s p) :
    s p = true := by
  unfold selected at sel
  by_cases lo : p < 45
  · have k : blocker p / 2 = p ∧ blocker p % 2 = 0 := by
      simp only [blocker, if_pos lo]
      omega
    rw [k.1, k.2] at sel
    cases hs : s p <;> simp_all
  · have k : blocker p / 2 = 89-p ∧ blocker p % 2 = 1 := by
      simp only [blocker, if_neg lo]
      omega
    rw [k.1, k.2] at sel
    have hm : 89-p ∈ sites := by simpa [foldSite, lo] using member
    have hr := paired (89-p) hm
    have hinv : 89-(89-p) = p := by omega
    rw [hinv] at hr
    cases hs : s (89-p) <;> simp_all

/-- A set meeting each listed reflection pair exactly once contains a physical progression. -/
theorem forces_progression (s : Nat → Bool)
    (paired : ∀ i ∈ sites, s (89-i) = !(s i)) :
    ∃ a d : Nat, 0 < d ∧ a+3*d < 90 ∧ s a = true ∧ s (a+d) = true ∧
      s (a+2*d) = true ∧ s (a+3*d) = true := by
  obtain ⟨i, hi, marked⟩ := every_orientation s
  obtain ⟨positive, room, listed⟩ := geometry ⟨i, hi⟩
  have hit : ∀ p ∈ positions (rowAt i), s p = true := by
    intro p hp
    have condition : p < 90 ∧ foldSite p ∈ sites := by
      simpa using List.all_eq_true.mp listed p hp
    exact transfer s paired condition.1 condition.2 (marked p hp)
  exact ⟨(rowAt i).1, (rowAt i).2, positive, room,
    hit _ (by simp [positions]), hit _ (by simp [positions]),
    hit _ (by simp [positions]), hit _ (by simp [positions])⟩

#print axioms every_orientation
#print axioms forces_progression
end Erdos142Interval90.FifteenReflectedPairs
