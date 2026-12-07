import Init

namespace NativeNormal891

def before : List Nat := [343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 385, 386, 387, 388, 389, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 416, 417, 418, 419, 420, 9197, 9198, 9199, 9276, 9277]
def excluded : List Nat := [383, 385, 386, 387, 388, 389, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 416, 417, 418, 419, 420]
def remaining : List Nat := [343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 9197, 9198, 9199, 9276, 9277]
def finalHosts : List (List Nat) := [[15, 249, 255, 261, 868, 874, 889, 1108, 1123, 1129, 1357, 1363, 1369],
  [45, 263, 281, 299, 894, 939, 957, 1157, 1175, 1193, 1390, 1408, 1453],
  [45, 263, 281, 299, 895, 940, 958, 1155, 1173, 1191, 1391, 1409, 1454],
  [45, 263, 281, 299, 902, 920, 965, 1135, 1180, 1198, 1395, 1413, 1431],
  [45, 91, 109, 154, 263, 281, 299, 324, 369, 387, 415, 433, 478]]
def possible281 : List Nat := [200, 478, 605, 894, 895, 939, 940, 957, 958, 965, 1155, 1157, 1173, 1175, 1180, 1191, 1390, 1391, 1409, 1431, 1454, 1576, 1590, 1592, 1608, 1610, 1807, 1808, 1809, 1843, 2059, 2090, 2103, 2104]

def digit (x i : Nat) : Nat := (x / 3^i) % 3
def in1173 (x : Nat) : Bool :=
  (digit x 1 + digit x 2 + digit x 3 + 2 * digit x 4 + digit x 5 + digit x 6) % 3 == 0

theorem filter_verified : before.filter (fun i => !(excluded.contains i)) = remaining := by decide

theorem any_surviving_mark {i : Nat} (h : i ∈ before) (gone : i ∉ excluded) : i ∈ remaining := by
  rw [← filter_verified, List.mem_filter]
  exact ⟨h, by simpa using gone⟩

theorem all_host_directions_inside : finalHosts.all (fun axes => axes.all in1173) = true := by decide

theorem any_host_direction_inside {axes : List Nat} {d : Nat}
    (host : axes ∈ finalHosts) (axis : d ∈ axes) : in1173 d = true := by
  have groups := List.all_eq_true.mp all_host_directions_inside
  exact List.all_eq_true.mp (groups axes host) d axis

theorem all_possible_hole_values_inside : possible281.all in1173 = true := by decide

theorem any_possible_hole_inside {t : Nat} (ht : t ∈ possible281) : in1173 t = true := by
  exact List.all_eq_true.mp all_possible_hole_values_inside t ht

theorem surviving_cardinalities :
    before.length = 64 ∧ excluded.length = 23 ∧ remaining.length = 41 ∧ possible281.length = 34 := by decide

/-- Every host containing p agrees with the chosen native host H.
A signed realization through p would put its required point u inside H. -/
theorem outside_impossible {Point Host : Type} (member : Host → Point → Prop)
    (inside : Point → Prop) (H : Host) (p u : Point) (signed : Prop)
    (unique : ∀ K, member K p → K = H)
    (contained : ∀ q, member H q → inside q)
    (supports : signed → ∃ K, member K p ∧ member K u)
    (outside : ¬inside u) : ¬signed := by
  intro hs
  obtain ⟨K, hp, hu⟩ := supports hs
  have eq := unique K hp
  subst K
  exact outside (contained u hu)

theorem transverse_counts : 4 * (364 - 121) = 972 ∧ 972 * 8 = 7776 ∧ 7776 * 3 = 23328 := by decide

end NativeNormal891

#print axioms NativeNormal891.filter_verified
#print axioms NativeNormal891.any_surviving_mark
#print axioms NativeNormal891.all_host_directions_inside
#print axioms NativeNormal891.any_host_direction_inside
#print axioms NativeNormal891.all_possible_hole_values_inside
#print axioms NativeNormal891.any_possible_hole_inside
#print axioms NativeNormal891.surviving_cardinalities
#print axioms NativeNormal891.outside_impossible
#print axioms NativeNormal891.transverse_counts

