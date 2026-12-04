import TreeRows

namespace W40Staged
open W40Board

def AtRow (r mask : Nat) (P : Prop) := mask.testBit r = true → P

theorem join {r m n : Nat} {P : Prop} (a : AtRow r m P) (b : AtRow r n P) :
    AtRow r (m ||| n) P := by
  intro h
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  exact h.elim a b

theorem opposite {r m : Nat} {b x : Bool} (h : AtRow r m (x = !b)) :
    AtRow r m (¬ x = b) := by
  intro hbit hx
  have both := h hbit
  cases b <;> simp_all

theorem clash {r m n : Nat} {x : Bool} (a : AtRow r m (x=false)) (b : AtRow r n (x=true)) :
    AtRow r (m &&& n) False := by
  intro h
  rw [Nat.testBit_and, Bool.and_eq_true] at h
  have h0 := a h.1
  have h1 := b h.2
  simp_all

theorem row1 {v : Nat → Bool} { l0 : Lit } (h : modelsClause v [l0]) : v l0.1 = l0.2 := by
  obtain ⟨l, hm, he⟩ := h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact he
theorem row2 {v : Nat → Bool} { l0 l1 : Lit } (h : modelsClause v [l0, l1]) : v l0.1 = l0.2 ∨ v l1.1 = l1.2 := by
  obtain ⟨l, hm, he⟩ := h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact (Or.inl he)
  · exact (Or.inr he)
theorem step2_0 {r m1 : Nat} { P0 P1 : Prop } (cl : P0 ∨ P1) (a1 : AtRow r m1 (¬ P1)) : AtRow r (m1) P0 := by
  intro h
  rcases cl with ok | ok
  · exact ok
  · exact (a1 h ok).elim
theorem step2_1 {r m0 : Nat} { P0 P1 : Prop } (cl : P0 ∨ P1) (a0 : AtRow r m0 (¬ P0)) : AtRow r (m0) P1 := by
  intro h
  rcases cl with ok | ok
  · exact (a0 h ok).elim
  · exact ok
theorem row3 {v : Nat → Bool} { l0 l1 l2 : Lit } (h : modelsClause v [l0, l1, l2]) : v l0.1 = l0.2 ∨ v l1.1 = l1.2 ∨ v l2.1 = l2.2 := by
  obtain ⟨l, hm, he⟩ := h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact (Or.inl he)
  · exact (Or.inr (Or.inl he))
  · exact (Or.inr (Or.inr he))
theorem step3_0 {r m1 m2 : Nat} { P0 P1 P2 : Prop } (cl : P0 ∨ P1 ∨ P2) (a1 : AtRow r m1 (¬ P1)) (a2 : AtRow r m2 (¬ P2)) : AtRow r (m1 &&& m2) P0 := by
  intro h
  simp only [Nat.testBit_and, Bool.and_eq_true] at h
  rcases cl with ok | ok | ok
  · exact ok
  · exact (a1 h.1 ok).elim
  · exact (a2 h.2 ok).elim
theorem step3_1 {r m0 m2 : Nat} { P0 P1 P2 : Prop } (cl : P0 ∨ P1 ∨ P2) (a0 : AtRow r m0 (¬ P0)) (a2 : AtRow r m2 (¬ P2)) : AtRow r (m0 &&& m2) P1 := by
  intro h
  simp only [Nat.testBit_and, Bool.and_eq_true] at h
  rcases cl with ok | ok | ok
  · exact (a0 h.1 ok).elim
  · exact ok
  · exact (a2 h.2 ok).elim
theorem step3_2 {r m0 m1 : Nat} { P0 P1 P2 : Prop } (cl : P0 ∨ P1 ∨ P2) (a0 : AtRow r m0 (¬ P0)) (a1 : AtRow r m1 (¬ P1)) : AtRow r (m0 &&& m1) P2 := by
  intro h
  simp only [Nat.testBit_and, Bool.and_eq_true] at h
  rcases cl with ok | ok | ok
  · exact (a0 h.1 ok).elim
  · exact (a1 h.2 ok).elim
  · exact ok
theorem row4 {v : Nat → Bool} { l0 l1 l2 l3 : Lit } (h : modelsClause v [l0, l1, l2, l3]) : v l0.1 = l0.2 ∨ v l1.1 = l1.2 ∨ v l2.1 = l2.2 ∨ v l3.1 = l3.2 := by
  obtain ⟨l, hm, he⟩ := h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact (Or.inl he)
  · exact (Or.inr (Or.inl he))
  · exact (Or.inr (Or.inr (Or.inl he)))
  · exact (Or.inr (Or.inr (Or.inr he)))
theorem step4_0 {r m1 m2 m3 : Nat} { P0 P1 P2 P3 : Prop } (cl : P0 ∨ P1 ∨ P2 ∨ P3) (a1 : AtRow r m1 (¬ P1)) (a2 : AtRow r m2 (¬ P2)) (a3 : AtRow r m3 (¬ P3)) : AtRow r (m1 &&& m2 &&& m3) P0 := by
  intro h
  simp only [Nat.testBit_and, Bool.and_eq_true] at h
  rcases cl with ok | ok | ok | ok
  · exact ok
  · exact (a1 h.1.1 ok).elim
  · exact (a2 h.1.2 ok).elim
  · exact (a3 h.2 ok).elim
theorem step4_1 {r m0 m2 m3 : Nat} { P0 P1 P2 P3 : Prop } (cl : P0 ∨ P1 ∨ P2 ∨ P3) (a0 : AtRow r m0 (¬ P0)) (a2 : AtRow r m2 (¬ P2)) (a3 : AtRow r m3 (¬ P3)) : AtRow r (m0 &&& m2 &&& m3) P1 := by
  intro h
  simp only [Nat.testBit_and, Bool.and_eq_true] at h
  rcases cl with ok | ok | ok | ok
  · exact (a0 h.1.1 ok).elim
  · exact ok
  · exact (a2 h.1.2 ok).elim
  · exact (a3 h.2 ok).elim
theorem step4_2 {r m0 m1 m3 : Nat} { P0 P1 P2 P3 : Prop } (cl : P0 ∨ P1 ∨ P2 ∨ P3) (a0 : AtRow r m0 (¬ P0)) (a1 : AtRow r m1 (¬ P1)) (a3 : AtRow r m3 (¬ P3)) : AtRow r (m0 &&& m1 &&& m3) P2 := by
  intro h
  simp only [Nat.testBit_and, Bool.and_eq_true] at h
  rcases cl with ok | ok | ok | ok
  · exact (a0 h.1.1 ok).elim
  · exact (a1 h.1.2 ok).elim
  · exact ok
  · exact (a3 h.2 ok).elim
theorem step4_3 {r m0 m1 m2 : Nat} { P0 P1 P2 P3 : Prop } (cl : P0 ∨ P1 ∨ P2 ∨ P3) (a0 : AtRow r m0 (¬ P0)) (a1 : AtRow r m1 (¬ P1)) (a2 : AtRow r m2 (¬ P2)) : AtRow r (m0 &&& m1 &&& m2) P3 := by
  intro h
  simp only [Nat.testBit_and, Bool.and_eq_true] at h
  rcases cl with ok | ok | ok | ok
  · exact (a0 h.1.1 ok).elim
  · exact (a1 h.1.2 ok).elim
  · exact (a2 h.2 ok).elim
  · exact ok


def tree : Tree := (.split 367 (.split 210 .leaf (.split 105 .leaf .leaf)) (.split 105 (.split 312 (.split 210 .leaf .leaf) (.split 210 .leaf (.split 549 .leaf .leaf))) .leaf))

set_option maxRecDepth 8192 in
def formula : List (List Lit) := [
  [(109, false), (110, true), (160, false)],
  [(132, false), (133, true), (160, false)],
  [(276, false), (277, true), (304, false)],
  [(320, false), (321, true), (530, false)],
  [(375, false), (376, true), (530, false)],
  [(404, true), (405, false), (476, true)],
  [(404, true), (406, false), (477, true)],
  [(466, true), (467, false), (550, true)],
  [(476, true), (479, false), (506, true)],
  [(479, true), (490, false), (511, true)],
  [(489, false), (490, true), (540, false)],
  [(504, false), (506, true), (511, false)],
  [(505, false), (506, true), (530, false)],
  [(510, false), (511, true), (540, false)],
  [(530, true), (534, false), (550, true)],
  [(1, false), (123, false), (319, false)],
  [(2, false), (134, false), (374, false)],
  [(3, false), (141, false), (395, false)],
  [(16, false), (219, false), (395, false)],
  [(28, false), (285, false), (395, false)],
  [(39, false), (340, false), (395, false)],
  [(105, false), (196, false), (277, false)],
  [(105, false), (196, false), (278, false)],
  [(105, false), (199, false), (304, false)],
  [(106, false), (210, false), (359, false)],
  [(107, false), (219, false), (395, false)],
  [(109, false), (238, false), (477, false)],
  [(110, false), (246, false), (504, false)],
  [(122, false), (312, false), (504, false)],
  [(133, false), (367, false), (504, false)],
  [(197, false), (285, false), (395, false)],
  [(208, false), (340, false), (395, false)],
  [(276, false), (360, false), (483, false)],
  [(276, false), (361, false), (492, false)],
  [(276, false), (362, false), (494, false)],
  [(277, false), (367, false), (504, false)],
  [(312, false), (504, false), (528, false)],
  [(321, false), (534, false), (556, false)],
  [(367, false), (504, false), (528, false)],
  [(368, false), (513, false), (549, false)],
  [(376, false), (534, false), (556, false)],
  [(504, false), (525, false), (540, false)],
  [(504, false), (528, false), (549, false)],
  [(534, false), (556, false), (559, false)],
  [(540, false), (550, false), (556, false)],
  [(0, true), (105, true), (197, true), (292, true)],
  [(0, true), (106, true), (208, true), (347, true)],
  [(0, true), (107, true), (226, true), (438, true)],
  [(3, true), (146, true), (430, true), (550, true)],
  [(16, true), (224, true), (430, true), (550, true)],
  [(16, true), (226, true), (437, true), (559, true)],
  [(28, true), (290, true), (430, true), (550, true)],
  [(39, true), (345, true), (430, true), (550, true)],
  [(50, true), (399, true), (466, true), (550, true)],
  [(141, true), (399, true), (466, true), (550, true)],
  [(219, true), (399, true), (466, true), (550, true)],
  [(285, true), (399, true), (466, true), (550, true)],
  [(340, true), (399, true), (466, true), (550, true)],
  [(399, true), (466, true), (550, true), (557, true)],
  [(399, true), (467, true), (553, true), (559, true)],
  [(440, true), (476, true), (506, true), (534, true)],
  [(582, false), (583, false)],
  [(50, false), (582, true)],
  [(0, true), (105, true), (198, true), (583, true)],
  [(0, true), (106, true), (209, true), (583, true)],
  [(584, false), (585, false)],
  [(0, true), (109, true), (585, true)],
  [(2, true), (132, true), (585, true)],
  [(15, true), (210, true), (585, true)],
  [(50, false), (395, false), (584, true)],
  [(588, false), (589, false)],
  [(1, true), (122, true), (589, true)],
  [(15, false), (211, false), (588, true)],
  [(656, false), (657, false)],
  [(658, false), (659, false)],
  [(109, false), (241, false), (656, true)],
  [(123, true), (320, true), (657, true)],
  [(134, true), (375, true), (657, true)],
  [(146, false), (658, true)],
  [(160, true), (476, true), (505, true), (659, true)],
  [(692, false), (693, false)],
  [(196, true), (276, true), (693, true)],
  [(219, false), (395, false), (692, true)],
  [(708, false), (709, false)],
  [(710, false), (711, false)],
  [(198, false), (299, false), (708, true)],
  [(209, false), (354, false), (708, true)],
  [(246, true), (505, true), (709, true)],
  [(224, false), (710, true)],
  [(210, true), (360, true), (484, true), (711, true)],
  [(210, true), (361, true), (489, true), (711, true)],
  [(211, true), (367, true), (505, true), (711, true)],
  [(238, true), (476, true), (505, true), (711, true)],
  [(718, false), (719, false)],
  [(226, false), (718, true)],
  [(199, true), (307, true), (495, true), (719, true)],
  [(210, true), (362, true), (495, true), (719, true)],
  [(210, true), (363, true), (498, true), (719, true)],
  [(241, true), (494, true), (550, true), (719, true)],
  [(756, false), (757, false)],
  [(758, false), (759, false)],
  [(276, false), (362, false), (756, true)],
  [(312, true), (505, true), (757, true)],
  [(319, true), (525, true), (757, true)],
  [(290, false), (758, true)],
  [(277, true), (367, true), (505, true), (759, true)],
  [(277, true), (368, true), (510, true), (759, true)],
  [(278, true), (374, true), (525, true), (759, true)],
  [(304, true), (476, true), (505, true), (759, true)],
  [(760, false), (761, false)],
  [(276, false), (363, false), (760, true)],
  [(278, true), (376, true), (761, true)],
  [(307, false), (494, false), (760, true)],
  [(312, true), (506, true), (761, true)],
  [(766, false), (767, false)],
  [(292, false), (766, true)],
  [(299, true), (466, true), (550, true), (767, true)],
  [(802, false), (803, false)],
  [(345, false), (802, true)],
  [(359, true), (476, true), (505, true), (803, true)],
  [(810, false), (811, false)],
  [(347, false), (810, true)],
  [(354, true), (466, true), (550, true), (811, true)],
  [(842, false), (843, false)],
  [(399, false), (842, true)],
  [(404, true), (476, true), (505, true), (843, true)],
  [(846, false), (847, false)],
  [(430, false), (846, true)],
  [(404, true), (476, true), (506, true), (847, true)],
  [(854, false), (855, false)],
  [(437, false), (854, true)],
  [(404, true), (477, true), (513, true), (855, true)],
  [(405, true), (483, true), (528, true), (855, true)],
  [(858, false), (859, false)],
  [(438, false), (858, true)],
  [(406, true), (492, true), (549, true), (859, true)],
  [(882, false), (883, false)],
  [(466, false), (882, true)],
  [(440, true), (476, true), (506, true), (883, true)],
  [(912, false), (913, false)],
  [(476, true), (506, true), (913, true)],
  [(484, false), (530, false), (912, true)],
  [(920, false), (921, false)],
  [(477, true), (513, true), (921, true)],
  [(483, true), (528, true), (921, true)],
  [(495, false), (553, false), (920, true)],
  [(924, false), (925, false)],
  [(492, true), (549, true), (925, true)],
  [(498, false), (557, false), (924, true)],
  [(976, false), (977, false)],
  [(528, true), (549, true), (977, true)],
  [(534, false), (557, false), (976, true)],
  [(440, false)],
  [(476, false)],
  [(395, true)],
  [(504, true)],
  [(556, true)],
  [(540, true)],
  [(0, false)],
  [(404, false)],
  [(506, false)]
]

def Sat (v : Nat → Bool) := ∀ c ∈ formula, modelsClause v c

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private theorem seeds (v : Nat → Bool) : AtRow (tree.row v) 7 (v 367 = true) ∧ AtRow (tree.row v) 41 (v 210 = true) ∧ AtRow (tree.row v) 214 (v 210 = false) ∧ AtRow (tree.row v) 250 (v 105 = true) ∧ AtRow (tree.row v) 260 (v 105 = false) ∧ AtRow (tree.row v) 504 (v 367 = false) ∧ AtRow (tree.row v) 24 (v 312 = true) ∧ AtRow (tree.row v) 224 (v 312 = false) ∧ AtRow (tree.row v) 64 (v 549 = true) ∧ AtRow (tree.row v) 128 (v 549 = false) := by
  cases e0 : v 367 with
  | false =>
    cases e1 : v 105 with
    | false =>
      have hrow : tree.row v = 8 := by simp [tree, Tree.row, Tree.count, e0, e1]
      rw [hrow]
      exact ⟨(fun h => ((by decide : ¬ (7:Nat).testBit 8 = true) h).elim), (fun h => ((by decide : ¬ (41:Nat).testBit 8 = true) h).elim), (fun h => ((by decide : ¬ (214:Nat).testBit 8 = true) h).elim), (fun h => ((by decide : ¬ (250:Nat).testBit 8 = true) h).elim), (fun _ => rfl), (fun _ => rfl), (fun h => ((by decide : ¬ (24:Nat).testBit 8 = true) h).elim), (fun h => ((by decide : ¬ (224:Nat).testBit 8 = true) h).elim), (fun h => ((by decide : ¬ (64:Nat).testBit 8 = true) h).elim), (fun h => ((by decide : ¬ (128:Nat).testBit 8 = true) h).elim)⟩
    | true =>
      cases e2 : v 312 with
      | false =>
        cases e3 : v 210 with
        | false =>
          cases e4 : v 549 with
          | false =>
            have hrow : tree.row v = 7 := by simp [tree, Tree.row, Tree.count, e0, e1, e2, e3, e4]
            rw [hrow]
            exact ⟨(fun h => ((by decide : ¬ (7:Nat).testBit 7 = true) h).elim), (fun h => ((by decide : ¬ (41:Nat).testBit 7 = true) h).elim), (fun _ => rfl), (fun _ => rfl), (fun h => ((by decide : ¬ (260:Nat).testBit 7 = true) h).elim), (fun _ => rfl), (fun h => ((by decide : ¬ (24:Nat).testBit 7 = true) h).elim), (fun _ => rfl), (fun h => ((by decide : ¬ (64:Nat).testBit 7 = true) h).elim), (fun _ => rfl)⟩
          | true =>
            have hrow : tree.row v = 6 := by simp [tree, Tree.row, Tree.count, e0, e1, e2, e3, e4]
            rw [hrow]
            exact ⟨(fun h => ((by decide : ¬ (7:Nat).testBit 6 = true) h).elim), (fun h => ((by decide : ¬ (41:Nat).testBit 6 = true) h).elim), (fun _ => rfl), (fun _ => rfl), (fun h => ((by decide : ¬ (260:Nat).testBit 6 = true) h).elim), (fun _ => rfl), (fun h => ((by decide : ¬ (24:Nat).testBit 6 = true) h).elim), (fun _ => rfl), (fun _ => rfl), (fun h => ((by decide : ¬ (128:Nat).testBit 6 = true) h).elim)⟩
        | true =>
          have hrow : tree.row v = 5 := by simp [tree, Tree.row, Tree.count, e0, e1, e2, e3]
          rw [hrow]
          exact ⟨(fun h => ((by decide : ¬ (7:Nat).testBit 5 = true) h).elim), (fun _ => rfl), (fun h => ((by decide : ¬ (214:Nat).testBit 5 = true) h).elim), (fun _ => rfl), (fun h => ((by decide : ¬ (260:Nat).testBit 5 = true) h).elim), (fun _ => rfl), (fun h => ((by decide : ¬ (24:Nat).testBit 5 = true) h).elim), (fun _ => rfl), (fun h => ((by decide : ¬ (64:Nat).testBit 5 = true) h).elim), (fun h => ((by decide : ¬ (128:Nat).testBit 5 = true) h).elim)⟩
      | true =>
        cases e3 : v 210 with
        | false =>
          have hrow : tree.row v = 4 := by simp [tree, Tree.row, Tree.count, e0, e1, e2, e3]
          rw [hrow]
          exact ⟨(fun h => ((by decide : ¬ (7:Nat).testBit 4 = true) h).elim), (fun h => ((by decide : ¬ (41:Nat).testBit 4 = true) h).elim), (fun _ => rfl), (fun _ => rfl), (fun h => ((by decide : ¬ (260:Nat).testBit 4 = true) h).elim), (fun _ => rfl), (fun _ => rfl), (fun h => ((by decide : ¬ (224:Nat).testBit 4 = true) h).elim), (fun h => ((by decide : ¬ (64:Nat).testBit 4 = true) h).elim), (fun h => ((by decide : ¬ (128:Nat).testBit 4 = true) h).elim)⟩
        | true =>
          have hrow : tree.row v = 3 := by simp [tree, Tree.row, Tree.count, e0, e1, e2, e3]
          rw [hrow]
          exact ⟨(fun h => ((by decide : ¬ (7:Nat).testBit 3 = true) h).elim), (fun _ => rfl), (fun h => ((by decide : ¬ (214:Nat).testBit 3 = true) h).elim), (fun _ => rfl), (fun h => ((by decide : ¬ (260:Nat).testBit 3 = true) h).elim), (fun _ => rfl), (fun _ => rfl), (fun h => ((by decide : ¬ (224:Nat).testBit 3 = true) h).elim), (fun h => ((by decide : ¬ (64:Nat).testBit 3 = true) h).elim), (fun h => ((by decide : ¬ (128:Nat).testBit 3 = true) h).elim)⟩
  | true =>
    cases e1 : v 210 with
    | false =>
      cases e2 : v 105 with
      | false =>
        have hrow : tree.row v = 2 := by simp [tree, Tree.row, Tree.count, e0, e1, e2]
        rw [hrow]
        exact ⟨(fun _ => rfl), (fun h => ((by decide : ¬ (41:Nat).testBit 2 = true) h).elim), (fun _ => rfl), (fun h => ((by decide : ¬ (250:Nat).testBit 2 = true) h).elim), (fun _ => rfl), (fun h => ((by decide : ¬ (504:Nat).testBit 2 = true) h).elim), (fun h => ((by decide : ¬ (24:Nat).testBit 2 = true) h).elim), (fun h => ((by decide : ¬ (224:Nat).testBit 2 = true) h).elim), (fun h => ((by decide : ¬ (64:Nat).testBit 2 = true) h).elim), (fun h => ((by decide : ¬ (128:Nat).testBit 2 = true) h).elim)⟩
      | true =>
        have hrow : tree.row v = 1 := by simp [tree, Tree.row, Tree.count, e0, e1, e2]
        rw [hrow]
        exact ⟨(fun _ => rfl), (fun h => ((by decide : ¬ (41:Nat).testBit 1 = true) h).elim), (fun _ => rfl), (fun _ => rfl), (fun h => ((by decide : ¬ (260:Nat).testBit 1 = true) h).elim), (fun h => ((by decide : ¬ (504:Nat).testBit 1 = true) h).elim), (fun h => ((by decide : ¬ (24:Nat).testBit 1 = true) h).elim), (fun h => ((by decide : ¬ (224:Nat).testBit 1 = true) h).elim), (fun h => ((by decide : ¬ (64:Nat).testBit 1 = true) h).elim), (fun h => ((by decide : ¬ (128:Nat).testBit 1 = true) h).elim)⟩
    | true =>
      have hrow : tree.row v = 0 := by simp [tree, Tree.row, Tree.count, e0, e1]
      rw [hrow]
      exact ⟨(fun _ => rfl), (fun _ => rfl), (fun h => ((by decide : ¬ (214:Nat).testBit 0 = true) h).elim), (fun h => ((by decide : ¬ (250:Nat).testBit 0 = true) h).elim), (fun h => ((by decide : ¬ (260:Nat).testBit 0 = true) h).elim), (fun h => ((by decide : ¬ (504:Nat).testBit 0 = true) h).elim), (fun h => ((by decide : ¬ (24:Nat).testBit 0 = true) h).elim), (fun h => ((by decide : ¬ (224:Nat).testBit 0 = true) h).elim), (fun h => ((by decide : ¬ (64:Nat).testBit 0 = true) h).elim), (fun h => ((by decide : ¬ (128:Nat).testBit 0 = true) h).elim)⟩

private theorem c0 (v : Nat → Bool) (hf : Sat v) : v 109 = false ∨ v 110 = true ∨ v 160 = false :=
  row3 (hf [(109, false), (110, true), (160, false)] (by decide +kernel))

private theorem c1 (v : Nat → Bool) (hf : Sat v) : v 132 = false ∨ v 133 = true ∨ v 160 = false :=
  row3 (hf [(132, false), (133, true), (160, false)] (by decide +kernel))

private theorem c2 (v : Nat → Bool) (hf : Sat v) : v 276 = false ∨ v 277 = true ∨ v 304 = false :=
  row3 (hf [(276, false), (277, true), (304, false)] (by decide +kernel))

private theorem c3 (v : Nat → Bool) (hf : Sat v) : v 320 = false ∨ v 321 = true ∨ v 530 = false :=
  row3 (hf [(320, false), (321, true), (530, false)] (by decide +kernel))

private theorem c4 (v : Nat → Bool) (hf : Sat v) : v 375 = false ∨ v 376 = true ∨ v 530 = false :=
  row3 (hf [(375, false), (376, true), (530, false)] (by decide +kernel))

private theorem c5 (v : Nat → Bool) (hf : Sat v) : v 404 = true ∨ v 405 = false ∨ v 476 = true :=
  row3 (hf [(404, true), (405, false), (476, true)] (by decide +kernel))

private theorem c6 (v : Nat → Bool) (hf : Sat v) : v 404 = true ∨ v 406 = false ∨ v 477 = true :=
  row3 (hf [(404, true), (406, false), (477, true)] (by decide +kernel))

private theorem c7 (v : Nat → Bool) (hf : Sat v) : v 466 = true ∨ v 467 = false ∨ v 550 = true :=
  row3 (hf [(466, true), (467, false), (550, true)] (by decide +kernel))

private theorem c8 (v : Nat → Bool) (hf : Sat v) : v 476 = true ∨ v 479 = false ∨ v 506 = true :=
  row3 (hf [(476, true), (479, false), (506, true)] (by decide +kernel))

private theorem c9 (v : Nat → Bool) (hf : Sat v) : v 479 = true ∨ v 490 = false ∨ v 511 = true :=
  row3 (hf [(479, true), (490, false), (511, true)] (by decide +kernel))

private theorem c10 (v : Nat → Bool) (hf : Sat v) : v 489 = false ∨ v 490 = true ∨ v 540 = false :=
  row3 (hf [(489, false), (490, true), (540, false)] (by decide +kernel))

private theorem c11 (v : Nat → Bool) (hf : Sat v) : v 504 = false ∨ v 506 = true ∨ v 511 = false :=
  row3 (hf [(504, false), (506, true), (511, false)] (by decide +kernel))

private theorem c12 (v : Nat → Bool) (hf : Sat v) : v 505 = false ∨ v 506 = true ∨ v 530 = false :=
  row3 (hf [(505, false), (506, true), (530, false)] (by decide +kernel))

private theorem c13 (v : Nat → Bool) (hf : Sat v) : v 510 = false ∨ v 511 = true ∨ v 540 = false :=
  row3 (hf [(510, false), (511, true), (540, false)] (by decide +kernel))

private theorem c14 (v : Nat → Bool) (hf : Sat v) : v 530 = true ∨ v 534 = false ∨ v 550 = true :=
  row3 (hf [(530, true), (534, false), (550, true)] (by decide +kernel))

private theorem c15 (v : Nat → Bool) (hf : Sat v) : v 1 = false ∨ v 123 = false ∨ v 319 = false :=
  row3 (hf [(1, false), (123, false), (319, false)] (by decide +kernel))

private theorem c16 (v : Nat → Bool) (hf : Sat v) : v 2 = false ∨ v 134 = false ∨ v 374 = false :=
  row3 (hf [(2, false), (134, false), (374, false)] (by decide +kernel))

private theorem c17 (v : Nat → Bool) (hf : Sat v) : v 3 = false ∨ v 141 = false ∨ v 395 = false :=
  row3 (hf [(3, false), (141, false), (395, false)] (by decide +kernel))

private theorem c18 (v : Nat → Bool) (hf : Sat v) : v 16 = false ∨ v 219 = false ∨ v 395 = false :=
  row3 (hf [(16, false), (219, false), (395, false)] (by decide +kernel))

private theorem c19 (v : Nat → Bool) (hf : Sat v) : v 28 = false ∨ v 285 = false ∨ v 395 = false :=
  row3 (hf [(28, false), (285, false), (395, false)] (by decide +kernel))

private theorem c20 (v : Nat → Bool) (hf : Sat v) : v 39 = false ∨ v 340 = false ∨ v 395 = false :=
  row3 (hf [(39, false), (340, false), (395, false)] (by decide +kernel))

private theorem c21 (v : Nat → Bool) (hf : Sat v) : v 105 = false ∨ v 196 = false ∨ v 277 = false :=
  row3 (hf [(105, false), (196, false), (277, false)] (by decide +kernel))

private theorem c22 (v : Nat → Bool) (hf : Sat v) : v 105 = false ∨ v 196 = false ∨ v 278 = false :=
  row3 (hf [(105, false), (196, false), (278, false)] (by decide +kernel))

private theorem c23 (v : Nat → Bool) (hf : Sat v) : v 105 = false ∨ v 199 = false ∨ v 304 = false :=
  row3 (hf [(105, false), (199, false), (304, false)] (by decide +kernel))

private theorem c24 (v : Nat → Bool) (hf : Sat v) : v 106 = false ∨ v 210 = false ∨ v 359 = false :=
  row3 (hf [(106, false), (210, false), (359, false)] (by decide +kernel))

private theorem c25 (v : Nat → Bool) (hf : Sat v) : v 107 = false ∨ v 219 = false ∨ v 395 = false :=
  row3 (hf [(107, false), (219, false), (395, false)] (by decide +kernel))

private theorem c26 (v : Nat → Bool) (hf : Sat v) : v 109 = false ∨ v 238 = false ∨ v 477 = false :=
  row3 (hf [(109, false), (238, false), (477, false)] (by decide +kernel))

private theorem c27 (v : Nat → Bool) (hf : Sat v) : v 110 = false ∨ v 246 = false ∨ v 504 = false :=
  row3 (hf [(110, false), (246, false), (504, false)] (by decide +kernel))

private theorem c28 (v : Nat → Bool) (hf : Sat v) : v 122 = false ∨ v 312 = false ∨ v 504 = false :=
  row3 (hf [(122, false), (312, false), (504, false)] (by decide +kernel))

private theorem c29 (v : Nat → Bool) (hf : Sat v) : v 133 = false ∨ v 367 = false ∨ v 504 = false :=
  row3 (hf [(133, false), (367, false), (504, false)] (by decide +kernel))

private theorem c30 (v : Nat → Bool) (hf : Sat v) : v 197 = false ∨ v 285 = false ∨ v 395 = false :=
  row3 (hf [(197, false), (285, false), (395, false)] (by decide +kernel))

private theorem c31 (v : Nat → Bool) (hf : Sat v) : v 208 = false ∨ v 340 = false ∨ v 395 = false :=
  row3 (hf [(208, false), (340, false), (395, false)] (by decide +kernel))

private theorem c32 (v : Nat → Bool) (hf : Sat v) : v 276 = false ∨ v 360 = false ∨ v 483 = false :=
  row3 (hf [(276, false), (360, false), (483, false)] (by decide +kernel))

private theorem c33 (v : Nat → Bool) (hf : Sat v) : v 276 = false ∨ v 361 = false ∨ v 492 = false :=
  row3 (hf [(276, false), (361, false), (492, false)] (by decide +kernel))

private theorem c34 (v : Nat → Bool) (hf : Sat v) : v 276 = false ∨ v 362 = false ∨ v 494 = false :=
  row3 (hf [(276, false), (362, false), (494, false)] (by decide +kernel))

private theorem c35 (v : Nat → Bool) (hf : Sat v) : v 277 = false ∨ v 367 = false ∨ v 504 = false :=
  row3 (hf [(277, false), (367, false), (504, false)] (by decide +kernel))

private theorem c36 (v : Nat → Bool) (hf : Sat v) : v 312 = false ∨ v 504 = false ∨ v 528 = false :=
  row3 (hf [(312, false), (504, false), (528, false)] (by decide +kernel))

private theorem c37 (v : Nat → Bool) (hf : Sat v) : v 321 = false ∨ v 534 = false ∨ v 556 = false :=
  row3 (hf [(321, false), (534, false), (556, false)] (by decide +kernel))

private theorem c38 (v : Nat → Bool) (hf : Sat v) : v 367 = false ∨ v 504 = false ∨ v 528 = false :=
  row3 (hf [(367, false), (504, false), (528, false)] (by decide +kernel))

private theorem c39 (v : Nat → Bool) (hf : Sat v) : v 368 = false ∨ v 513 = false ∨ v 549 = false :=
  row3 (hf [(368, false), (513, false), (549, false)] (by decide +kernel))

private theorem c40 (v : Nat → Bool) (hf : Sat v) : v 376 = false ∨ v 534 = false ∨ v 556 = false :=
  row3 (hf [(376, false), (534, false), (556, false)] (by decide +kernel))

private theorem c41 (v : Nat → Bool) (hf : Sat v) : v 504 = false ∨ v 525 = false ∨ v 540 = false :=
  row3 (hf [(504, false), (525, false), (540, false)] (by decide +kernel))

private theorem c42 (v : Nat → Bool) (hf : Sat v) : v 504 = false ∨ v 528 = false ∨ v 549 = false :=
  row3 (hf [(504, false), (528, false), (549, false)] (by decide +kernel))

private theorem c43 (v : Nat → Bool) (hf : Sat v) : v 534 = false ∨ v 556 = false ∨ v 559 = false :=
  row3 (hf [(534, false), (556, false), (559, false)] (by decide +kernel))

private theorem c44 (v : Nat → Bool) (hf : Sat v) : v 540 = false ∨ v 550 = false ∨ v 556 = false :=
  row3 (hf [(540, false), (550, false), (556, false)] (by decide +kernel))

private theorem c45 (v : Nat → Bool) (hf : Sat v) : v 0 = true ∨ v 105 = true ∨ v 197 = true ∨ v 292 = true :=
  row4 (hf [(0, true), (105, true), (197, true), (292, true)] (by decide +kernel))

private theorem c46 (v : Nat → Bool) (hf : Sat v) : v 0 = true ∨ v 106 = true ∨ v 208 = true ∨ v 347 = true :=
  row4 (hf [(0, true), (106, true), (208, true), (347, true)] (by decide +kernel))

private theorem c47 (v : Nat → Bool) (hf : Sat v) : v 0 = true ∨ v 107 = true ∨ v 226 = true ∨ v 438 = true :=
  row4 (hf [(0, true), (107, true), (226, true), (438, true)] (by decide +kernel))

private theorem c48 (v : Nat → Bool) (hf : Sat v) : v 3 = true ∨ v 146 = true ∨ v 430 = true ∨ v 550 = true :=
  row4 (hf [(3, true), (146, true), (430, true), (550, true)] (by decide +kernel))

private theorem c49 (v : Nat → Bool) (hf : Sat v) : v 16 = true ∨ v 224 = true ∨ v 430 = true ∨ v 550 = true :=
  row4 (hf [(16, true), (224, true), (430, true), (550, true)] (by decide +kernel))

private theorem c50 (v : Nat → Bool) (hf : Sat v) : v 16 = true ∨ v 226 = true ∨ v 437 = true ∨ v 559 = true :=
  row4 (hf [(16, true), (226, true), (437, true), (559, true)] (by decide +kernel))

private theorem c51 (v : Nat → Bool) (hf : Sat v) : v 28 = true ∨ v 290 = true ∨ v 430 = true ∨ v 550 = true :=
  row4 (hf [(28, true), (290, true), (430, true), (550, true)] (by decide +kernel))

private theorem c52 (v : Nat → Bool) (hf : Sat v) : v 39 = true ∨ v 345 = true ∨ v 430 = true ∨ v 550 = true :=
  row4 (hf [(39, true), (345, true), (430, true), (550, true)] (by decide +kernel))

private theorem c53 (v : Nat → Bool) (hf : Sat v) : v 50 = true ∨ v 399 = true ∨ v 466 = true ∨ v 550 = true :=
  row4 (hf [(50, true), (399, true), (466, true), (550, true)] (by decide +kernel))

private theorem c54 (v : Nat → Bool) (hf : Sat v) : v 141 = true ∨ v 399 = true ∨ v 466 = true ∨ v 550 = true :=
  row4 (hf [(141, true), (399, true), (466, true), (550, true)] (by decide +kernel))

private theorem c55 (v : Nat → Bool) (hf : Sat v) : v 219 = true ∨ v 399 = true ∨ v 466 = true ∨ v 550 = true :=
  row4 (hf [(219, true), (399, true), (466, true), (550, true)] (by decide +kernel))

private theorem c56 (v : Nat → Bool) (hf : Sat v) : v 285 = true ∨ v 399 = true ∨ v 466 = true ∨ v 550 = true :=
  row4 (hf [(285, true), (399, true), (466, true), (550, true)] (by decide +kernel))

private theorem c57 (v : Nat → Bool) (hf : Sat v) : v 340 = true ∨ v 399 = true ∨ v 466 = true ∨ v 550 = true :=
  row4 (hf [(340, true), (399, true), (466, true), (550, true)] (by decide +kernel))

private theorem c58 (v : Nat → Bool) (hf : Sat v) : v 399 = true ∨ v 466 = true ∨ v 550 = true ∨ v 557 = true :=
  row4 (hf [(399, true), (466, true), (550, true), (557, true)] (by decide +kernel))

private theorem c59 (v : Nat → Bool) (hf : Sat v) : v 399 = true ∨ v 467 = true ∨ v 553 = true ∨ v 559 = true :=
  row4 (hf [(399, true), (467, true), (553, true), (559, true)] (by decide +kernel))

private theorem c60 (v : Nat → Bool) (hf : Sat v) : v 440 = true ∨ v 476 = true ∨ v 506 = true ∨ v 534 = true :=
  row4 (hf [(440, true), (476, true), (506, true), (534, true)] (by decide +kernel))

private theorem c61 (v : Nat → Bool) (hf : Sat v) : v 582 = false ∨ v 583 = false :=
  row2 (hf [(582, false), (583, false)] (by decide +kernel))

private theorem c62 (v : Nat → Bool) (hf : Sat v) : v 50 = false ∨ v 582 = true :=
  row2 (hf [(50, false), (582, true)] (by decide +kernel))

private theorem c63 (v : Nat → Bool) (hf : Sat v) : v 0 = true ∨ v 105 = true ∨ v 198 = true ∨ v 583 = true :=
  row4 (hf [(0, true), (105, true), (198, true), (583, true)] (by decide +kernel))

private theorem c64 (v : Nat → Bool) (hf : Sat v) : v 0 = true ∨ v 106 = true ∨ v 209 = true ∨ v 583 = true :=
  row4 (hf [(0, true), (106, true), (209, true), (583, true)] (by decide +kernel))

private theorem c65 (v : Nat → Bool) (hf : Sat v) : v 584 = false ∨ v 585 = false :=
  row2 (hf [(584, false), (585, false)] (by decide +kernel))

private theorem c66 (v : Nat → Bool) (hf : Sat v) : v 0 = true ∨ v 109 = true ∨ v 585 = true :=
  row3 (hf [(0, true), (109, true), (585, true)] (by decide +kernel))

private theorem c67 (v : Nat → Bool) (hf : Sat v) : v 2 = true ∨ v 132 = true ∨ v 585 = true :=
  row3 (hf [(2, true), (132, true), (585, true)] (by decide +kernel))

private theorem c68 (v : Nat → Bool) (hf : Sat v) : v 15 = true ∨ v 210 = true ∨ v 585 = true :=
  row3 (hf [(15, true), (210, true), (585, true)] (by decide +kernel))

private theorem c69 (v : Nat → Bool) (hf : Sat v) : v 50 = false ∨ v 395 = false ∨ v 584 = true :=
  row3 (hf [(50, false), (395, false), (584, true)] (by decide +kernel))

private theorem c70 (v : Nat → Bool) (hf : Sat v) : v 588 = false ∨ v 589 = false :=
  row2 (hf [(588, false), (589, false)] (by decide +kernel))

private theorem c71 (v : Nat → Bool) (hf : Sat v) : v 1 = true ∨ v 122 = true ∨ v 589 = true :=
  row3 (hf [(1, true), (122, true), (589, true)] (by decide +kernel))

private theorem c72 (v : Nat → Bool) (hf : Sat v) : v 15 = false ∨ v 211 = false ∨ v 588 = true :=
  row3 (hf [(15, false), (211, false), (588, true)] (by decide +kernel))

private theorem c73 (v : Nat → Bool) (hf : Sat v) : v 656 = false ∨ v 657 = false :=
  row2 (hf [(656, false), (657, false)] (by decide +kernel))

private theorem c74 (v : Nat → Bool) (hf : Sat v) : v 658 = false ∨ v 659 = false :=
  row2 (hf [(658, false), (659, false)] (by decide +kernel))

private theorem c75 (v : Nat → Bool) (hf : Sat v) : v 109 = false ∨ v 241 = false ∨ v 656 = true :=
  row3 (hf [(109, false), (241, false), (656, true)] (by decide +kernel))

private theorem c76 (v : Nat → Bool) (hf : Sat v) : v 123 = true ∨ v 320 = true ∨ v 657 = true :=
  row3 (hf [(123, true), (320, true), (657, true)] (by decide +kernel))

private theorem c77 (v : Nat → Bool) (hf : Sat v) : v 134 = true ∨ v 375 = true ∨ v 657 = true :=
  row3 (hf [(134, true), (375, true), (657, true)] (by decide +kernel))

private theorem c78 (v : Nat → Bool) (hf : Sat v) : v 146 = false ∨ v 658 = true :=
  row2 (hf [(146, false), (658, true)] (by decide +kernel))

private theorem c79 (v : Nat → Bool) (hf : Sat v) : v 160 = true ∨ v 476 = true ∨ v 505 = true ∨ v 659 = true :=
  row4 (hf [(160, true), (476, true), (505, true), (659, true)] (by decide +kernel))

private theorem c80 (v : Nat → Bool) (hf : Sat v) : v 692 = false ∨ v 693 = false :=
  row2 (hf [(692, false), (693, false)] (by decide +kernel))

private theorem c81 (v : Nat → Bool) (hf : Sat v) : v 196 = true ∨ v 276 = true ∨ v 693 = true :=
  row3 (hf [(196, true), (276, true), (693, true)] (by decide +kernel))

private theorem c82 (v : Nat → Bool) (hf : Sat v) : v 219 = false ∨ v 395 = false ∨ v 692 = true :=
  row3 (hf [(219, false), (395, false), (692, true)] (by decide +kernel))

private theorem c83 (v : Nat → Bool) (hf : Sat v) : v 708 = false ∨ v 709 = false :=
  row2 (hf [(708, false), (709, false)] (by decide +kernel))

private theorem c84 (v : Nat → Bool) (hf : Sat v) : v 710 = false ∨ v 711 = false :=
  row2 (hf [(710, false), (711, false)] (by decide +kernel))

private theorem c85 (v : Nat → Bool) (hf : Sat v) : v 198 = false ∨ v 299 = false ∨ v 708 = true :=
  row3 (hf [(198, false), (299, false), (708, true)] (by decide +kernel))

private theorem c86 (v : Nat → Bool) (hf : Sat v) : v 209 = false ∨ v 354 = false ∨ v 708 = true :=
  row3 (hf [(209, false), (354, false), (708, true)] (by decide +kernel))

private theorem c87 (v : Nat → Bool) (hf : Sat v) : v 246 = true ∨ v 505 = true ∨ v 709 = true :=
  row3 (hf [(246, true), (505, true), (709, true)] (by decide +kernel))

private theorem c88 (v : Nat → Bool) (hf : Sat v) : v 224 = false ∨ v 710 = true :=
  row2 (hf [(224, false), (710, true)] (by decide +kernel))

private theorem c89 (v : Nat → Bool) (hf : Sat v) : v 210 = true ∨ v 360 = true ∨ v 484 = true ∨ v 711 = true :=
  row4 (hf [(210, true), (360, true), (484, true), (711, true)] (by decide +kernel))

private theorem c90 (v : Nat → Bool) (hf : Sat v) : v 210 = true ∨ v 361 = true ∨ v 489 = true ∨ v 711 = true :=
  row4 (hf [(210, true), (361, true), (489, true), (711, true)] (by decide +kernel))

private theorem c91 (v : Nat → Bool) (hf : Sat v) : v 211 = true ∨ v 367 = true ∨ v 505 = true ∨ v 711 = true :=
  row4 (hf [(211, true), (367, true), (505, true), (711, true)] (by decide +kernel))

private theorem c92 (v : Nat → Bool) (hf : Sat v) : v 238 = true ∨ v 476 = true ∨ v 505 = true ∨ v 711 = true :=
  row4 (hf [(238, true), (476, true), (505, true), (711, true)] (by decide +kernel))

private theorem c93 (v : Nat → Bool) (hf : Sat v) : v 718 = false ∨ v 719 = false :=
  row2 (hf [(718, false), (719, false)] (by decide +kernel))

private theorem c94 (v : Nat → Bool) (hf : Sat v) : v 226 = false ∨ v 718 = true :=
  row2 (hf [(226, false), (718, true)] (by decide +kernel))

private theorem c95 (v : Nat → Bool) (hf : Sat v) : v 199 = true ∨ v 307 = true ∨ v 495 = true ∨ v 719 = true :=
  row4 (hf [(199, true), (307, true), (495, true), (719, true)] (by decide +kernel))

private theorem c96 (v : Nat → Bool) (hf : Sat v) : v 210 = true ∨ v 362 = true ∨ v 495 = true ∨ v 719 = true :=
  row4 (hf [(210, true), (362, true), (495, true), (719, true)] (by decide +kernel))

private theorem c97 (v : Nat → Bool) (hf : Sat v) : v 210 = true ∨ v 363 = true ∨ v 498 = true ∨ v 719 = true :=
  row4 (hf [(210, true), (363, true), (498, true), (719, true)] (by decide +kernel))

private theorem c98 (v : Nat → Bool) (hf : Sat v) : v 241 = true ∨ v 494 = true ∨ v 550 = true ∨ v 719 = true :=
  row4 (hf [(241, true), (494, true), (550, true), (719, true)] (by decide +kernel))

private theorem c99 (v : Nat → Bool) (hf : Sat v) : v 756 = false ∨ v 757 = false :=
  row2 (hf [(756, false), (757, false)] (by decide +kernel))

private theorem c100 (v : Nat → Bool) (hf : Sat v) : v 758 = false ∨ v 759 = false :=
  row2 (hf [(758, false), (759, false)] (by decide +kernel))

private theorem c101 (v : Nat → Bool) (hf : Sat v) : v 276 = false ∨ v 362 = false ∨ v 756 = true :=
  row3 (hf [(276, false), (362, false), (756, true)] (by decide +kernel))

private theorem c102 (v : Nat → Bool) (hf : Sat v) : v 312 = true ∨ v 505 = true ∨ v 757 = true :=
  row3 (hf [(312, true), (505, true), (757, true)] (by decide +kernel))

private theorem c103 (v : Nat → Bool) (hf : Sat v) : v 319 = true ∨ v 525 = true ∨ v 757 = true :=
  row3 (hf [(319, true), (525, true), (757, true)] (by decide +kernel))

private theorem c104 (v : Nat → Bool) (hf : Sat v) : v 290 = false ∨ v 758 = true :=
  row2 (hf [(290, false), (758, true)] (by decide +kernel))

private theorem c105 (v : Nat → Bool) (hf : Sat v) : v 277 = true ∨ v 367 = true ∨ v 505 = true ∨ v 759 = true :=
  row4 (hf [(277, true), (367, true), (505, true), (759, true)] (by decide +kernel))

private theorem c106 (v : Nat → Bool) (hf : Sat v) : v 277 = true ∨ v 368 = true ∨ v 510 = true ∨ v 759 = true :=
  row4 (hf [(277, true), (368, true), (510, true), (759, true)] (by decide +kernel))

private theorem c107 (v : Nat → Bool) (hf : Sat v) : v 278 = true ∨ v 374 = true ∨ v 525 = true ∨ v 759 = true :=
  row4 (hf [(278, true), (374, true), (525, true), (759, true)] (by decide +kernel))

private theorem c108 (v : Nat → Bool) (hf : Sat v) : v 304 = true ∨ v 476 = true ∨ v 505 = true ∨ v 759 = true :=
  row4 (hf [(304, true), (476, true), (505, true), (759, true)] (by decide +kernel))

private theorem c109 (v : Nat → Bool) (hf : Sat v) : v 760 = false ∨ v 761 = false :=
  row2 (hf [(760, false), (761, false)] (by decide +kernel))

private theorem c110 (v : Nat → Bool) (hf : Sat v) : v 276 = false ∨ v 363 = false ∨ v 760 = true :=
  row3 (hf [(276, false), (363, false), (760, true)] (by decide +kernel))

private theorem c111 (v : Nat → Bool) (hf : Sat v) : v 278 = true ∨ v 376 = true ∨ v 761 = true :=
  row3 (hf [(278, true), (376, true), (761, true)] (by decide +kernel))

private theorem c112 (v : Nat → Bool) (hf : Sat v) : v 307 = false ∨ v 494 = false ∨ v 760 = true :=
  row3 (hf [(307, false), (494, false), (760, true)] (by decide +kernel))

private theorem c113 (v : Nat → Bool) (hf : Sat v) : v 312 = true ∨ v 506 = true ∨ v 761 = true :=
  row3 (hf [(312, true), (506, true), (761, true)] (by decide +kernel))

private theorem c114 (v : Nat → Bool) (hf : Sat v) : v 766 = false ∨ v 767 = false :=
  row2 (hf [(766, false), (767, false)] (by decide +kernel))

private theorem c115 (v : Nat → Bool) (hf : Sat v) : v 292 = false ∨ v 766 = true :=
  row2 (hf [(292, false), (766, true)] (by decide +kernel))

private theorem c116 (v : Nat → Bool) (hf : Sat v) : v 299 = true ∨ v 466 = true ∨ v 550 = true ∨ v 767 = true :=
  row4 (hf [(299, true), (466, true), (550, true), (767, true)] (by decide +kernel))

private theorem c117 (v : Nat → Bool) (hf : Sat v) : v 802 = false ∨ v 803 = false :=
  row2 (hf [(802, false), (803, false)] (by decide +kernel))

private theorem c118 (v : Nat → Bool) (hf : Sat v) : v 345 = false ∨ v 802 = true :=
  row2 (hf [(345, false), (802, true)] (by decide +kernel))

private theorem c119 (v : Nat → Bool) (hf : Sat v) : v 359 = true ∨ v 476 = true ∨ v 505 = true ∨ v 803 = true :=
  row4 (hf [(359, true), (476, true), (505, true), (803, true)] (by decide +kernel))

private theorem c120 (v : Nat → Bool) (hf : Sat v) : v 810 = false ∨ v 811 = false :=
  row2 (hf [(810, false), (811, false)] (by decide +kernel))

private theorem c121 (v : Nat → Bool) (hf : Sat v) : v 347 = false ∨ v 810 = true :=
  row2 (hf [(347, false), (810, true)] (by decide +kernel))

private theorem c122 (v : Nat → Bool) (hf : Sat v) : v 354 = true ∨ v 466 = true ∨ v 550 = true ∨ v 811 = true :=
  row4 (hf [(354, true), (466, true), (550, true), (811, true)] (by decide +kernel))

private theorem c123 (v : Nat → Bool) (hf : Sat v) : v 842 = false ∨ v 843 = false :=
  row2 (hf [(842, false), (843, false)] (by decide +kernel))

private theorem c124 (v : Nat → Bool) (hf : Sat v) : v 399 = false ∨ v 842 = true :=
  row2 (hf [(399, false), (842, true)] (by decide +kernel))

private theorem c125 (v : Nat → Bool) (hf : Sat v) : v 404 = true ∨ v 476 = true ∨ v 505 = true ∨ v 843 = true :=
  row4 (hf [(404, true), (476, true), (505, true), (843, true)] (by decide +kernel))

private theorem c126 (v : Nat → Bool) (hf : Sat v) : v 846 = false ∨ v 847 = false :=
  row2 (hf [(846, false), (847, false)] (by decide +kernel))

private theorem c127 (v : Nat → Bool) (hf : Sat v) : v 430 = false ∨ v 846 = true :=
  row2 (hf [(430, false), (846, true)] (by decide +kernel))

private theorem c128 (v : Nat → Bool) (hf : Sat v) : v 404 = true ∨ v 476 = true ∨ v 506 = true ∨ v 847 = true :=
  row4 (hf [(404, true), (476, true), (506, true), (847, true)] (by decide +kernel))

private theorem c129 (v : Nat → Bool) (hf : Sat v) : v 854 = false ∨ v 855 = false :=
  row2 (hf [(854, false), (855, false)] (by decide +kernel))

private theorem c130 (v : Nat → Bool) (hf : Sat v) : v 437 = false ∨ v 854 = true :=
  row2 (hf [(437, false), (854, true)] (by decide +kernel))

private theorem c131 (v : Nat → Bool) (hf : Sat v) : v 404 = true ∨ v 477 = true ∨ v 513 = true ∨ v 855 = true :=
  row4 (hf [(404, true), (477, true), (513, true), (855, true)] (by decide +kernel))

private theorem c132 (v : Nat → Bool) (hf : Sat v) : v 405 = true ∨ v 483 = true ∨ v 528 = true ∨ v 855 = true :=
  row4 (hf [(405, true), (483, true), (528, true), (855, true)] (by decide +kernel))

private theorem c133 (v : Nat → Bool) (hf : Sat v) : v 858 = false ∨ v 859 = false :=
  row2 (hf [(858, false), (859, false)] (by decide +kernel))

private theorem c134 (v : Nat → Bool) (hf : Sat v) : v 438 = false ∨ v 858 = true :=
  row2 (hf [(438, false), (858, true)] (by decide +kernel))

private theorem c135 (v : Nat → Bool) (hf : Sat v) : v 406 = true ∨ v 492 = true ∨ v 549 = true ∨ v 859 = true :=
  row4 (hf [(406, true), (492, true), (549, true), (859, true)] (by decide +kernel))

private theorem c136 (v : Nat → Bool) (hf : Sat v) : v 882 = false ∨ v 883 = false :=
  row2 (hf [(882, false), (883, false)] (by decide +kernel))

private theorem c137 (v : Nat → Bool) (hf : Sat v) : v 466 = false ∨ v 882 = true :=
  row2 (hf [(466, false), (882, true)] (by decide +kernel))

private theorem c138 (v : Nat → Bool) (hf : Sat v) : v 440 = true ∨ v 476 = true ∨ v 506 = true ∨ v 883 = true :=
  row4 (hf [(440, true), (476, true), (506, true), (883, true)] (by decide +kernel))

private theorem c139 (v : Nat → Bool) (hf : Sat v) : v 912 = false ∨ v 913 = false :=
  row2 (hf [(912, false), (913, false)] (by decide +kernel))

private theorem c140 (v : Nat → Bool) (hf : Sat v) : v 476 = true ∨ v 506 = true ∨ v 913 = true :=
  row3 (hf [(476, true), (506, true), (913, true)] (by decide +kernel))

private theorem c141 (v : Nat → Bool) (hf : Sat v) : v 484 = false ∨ v 530 = false ∨ v 912 = true :=
  row3 (hf [(484, false), (530, false), (912, true)] (by decide +kernel))

private theorem c142 (v : Nat → Bool) (hf : Sat v) : v 920 = false ∨ v 921 = false :=
  row2 (hf [(920, false), (921, false)] (by decide +kernel))

private theorem c143 (v : Nat → Bool) (hf : Sat v) : v 477 = true ∨ v 513 = true ∨ v 921 = true :=
  row3 (hf [(477, true), (513, true), (921, true)] (by decide +kernel))

private theorem c144 (v : Nat → Bool) (hf : Sat v) : v 483 = true ∨ v 528 = true ∨ v 921 = true :=
  row3 (hf [(483, true), (528, true), (921, true)] (by decide +kernel))

private theorem c145 (v : Nat → Bool) (hf : Sat v) : v 495 = false ∨ v 553 = false ∨ v 920 = true :=
  row3 (hf [(495, false), (553, false), (920, true)] (by decide +kernel))

private theorem c146 (v : Nat → Bool) (hf : Sat v) : v 924 = false ∨ v 925 = false :=
  row2 (hf [(924, false), (925, false)] (by decide +kernel))

private theorem c147 (v : Nat → Bool) (hf : Sat v) : v 492 = true ∨ v 549 = true ∨ v 925 = true :=
  row3 (hf [(492, true), (549, true), (925, true)] (by decide +kernel))

private theorem c148 (v : Nat → Bool) (hf : Sat v) : v 498 = false ∨ v 557 = false ∨ v 924 = true :=
  row3 (hf [(498, false), (557, false), (924, true)] (by decide +kernel))

private theorem c149 (v : Nat → Bool) (hf : Sat v) : v 976 = false ∨ v 977 = false :=
  row2 (hf [(976, false), (977, false)] (by decide +kernel))

private theorem c150 (v : Nat → Bool) (hf : Sat v) : v 528 = true ∨ v 549 = true ∨ v 977 = true :=
  row3 (hf [(528, true), (549, true), (977, true)] (by decide +kernel))

private theorem c151 (v : Nat → Bool) (hf : Sat v) : v 534 = false ∨ v 557 = false ∨ v 976 = true :=
  row3 (hf [(534, false), (557, false), (976, true)] (by decide +kernel))

private theorem c152 (v : Nat → Bool) (hf : Sat v) : v 440 = false :=
  row1 (hf [(440, false)] (by decide +kernel))

private theorem c153 (v : Nat → Bool) (hf : Sat v) : v 476 = false :=
  row1 (hf [(476, false)] (by decide +kernel))

private theorem c154 (v : Nat → Bool) (hf : Sat v) : v 395 = true :=
  row1 (hf [(395, true)] (by decide +kernel))

private theorem c155 (v : Nat → Bool) (hf : Sat v) : v 504 = true :=
  row1 (hf [(504, true)] (by decide +kernel))

private theorem c156 (v : Nat → Bool) (hf : Sat v) : v 556 = true :=
  row1 (hf [(556, true)] (by decide +kernel))

private theorem c157 (v : Nat → Bool) (hf : Sat v) : v 540 = true :=
  row1 (hf [(540, true)] (by decide +kernel))

private theorem c158 (v : Nat → Bool) (hf : Sat v) : v 0 = false :=
  row1 (hf [(0, false)] (by decide +kernel))

private theorem c159 (v : Nat → Bool) (hf : Sat v) : v 404 = false :=
  row1 (hf [(404, false)] (by decide +kernel))

private theorem c160 (v : Nat → Bool) (hf : Sat v) : v 506 = false :=
  row1 (hf [(506, false)] (by decide +kernel))

private theorem f0 (v : Nat → Bool) (_hf : Sat v) : AtRow (tree.row v) 7 (v 367 = true) :=
  (seeds v).1

private theorem f1 (v : Nat → Bool) (_hf : Sat v) : AtRow (tree.row v) 41 (v 210 = true) :=
  (seeds v).2.1

private theorem f2 (v : Nat → Bool) (_hf : Sat v) : AtRow (tree.row v) 214 (v 210 = false) :=
  (seeds v).2.2.1

private theorem f3 (v : Nat → Bool) (_hf : Sat v) : AtRow (tree.row v) 250 (v 105 = true) :=
  (seeds v).2.2.2.1

private theorem f4 (v : Nat → Bool) (_hf : Sat v) : AtRow (tree.row v) 260 (v 105 = false) :=
  (seeds v).2.2.2.2.1

private theorem f5 (v : Nat → Bool) (_hf : Sat v) : AtRow (tree.row v) 504 (v 367 = false) :=
  (seeds v).2.2.2.2.2.1

private theorem f6 (v : Nat → Bool) (_hf : Sat v) : AtRow (tree.row v) 24 (v 312 = true) :=
  (seeds v).2.2.2.2.2.2.1

private theorem f7 (v : Nat → Bool) (_hf : Sat v) : AtRow (tree.row v) 224 (v 312 = false) :=
  (seeds v).2.2.2.2.2.2.2.1

private theorem f8 (v : Nat → Bool) (_hf : Sat v) : AtRow (tree.row v) 64 (v 549 = true) :=
  (seeds v).2.2.2.2.2.2.2.2.1

private theorem f9 (v : Nat → Bool) (_hf : Sat v) : AtRow (tree.row v) 128 (v 549 = false) :=
  (seeds v).2.2.2.2.2.2.2.2.2

private theorem f10 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 440 = false) :=
  (fun _ => c152 v hf)

private theorem f11 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 476 = false) :=
  (fun _ => c153 v hf)

private theorem f12 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 395 = true) :=
  (fun _ => c154 v hf)

private theorem f13 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 504 = true) :=
  (fun _ => c155 v hf)

private theorem f14 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 556 = true) :=
  (fun _ => c156 v hf)

private theorem f15 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 540 = true) :=
  (fun _ => c157 v hf)

private theorem f16 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 0 = false) :=
  (fun _ => c158 v hf)

private theorem f17 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 404 = false) :=
  (fun _ => c159 v hf)

private theorem f18 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 506 = false) :=
  (fun _ => c160 v hf)

private theorem f19 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 405 = false) :=
  (step3_1 (c5 v hf) (opposite (f17 v hf)) (opposite (f11 v hf)))

private theorem f20 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 479 = false) :=
  (step3_1 (c8 v hf) (opposite (f11 v hf)) (opposite (f18 v hf)))

private theorem f21 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 511 = false) :=
  (step3_2 (c11 v hf) (opposite (f13 v hf)) (opposite (f18 v hf)))

private theorem f22 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 510 = false) :=
  (step3_0 (c13 v hf) (opposite (f21 v hf)) (opposite (f15 v hf)))

private theorem f23 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 24 (v 122 = false) :=
  (step3_0 (c28 v hf) (opposite (f6 v hf)) (opposite (f13 v hf)))

private theorem f24 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 7 (v 133 = false) :=
  (step3_0 (c29 v hf) (opposite (f0 v hf)) (opposite (f13 v hf)))

private theorem f25 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 7 (v 277 = false) :=
  (step3_0 (c35 v hf) (opposite (f0 v hf)) (opposite (f13 v hf)))

private theorem f26 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 24 (v 528 = false) :=
  (step3_2 (c36 v hf) (opposite (f6 v hf)) (opposite (f13 v hf)))

private theorem f27 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 31 (v 528 = false) :=
  (join (f26 v hf) (step3_2 (c38 v hf) (opposite (f0 v hf)) (opposite (f13 v hf))))

private theorem f28 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 525 = false) :=
  (step3_1 (c41 v hf) (opposite (f13 v hf)) (opposite (f15 v hf)))

private theorem f29 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 95 (v 528 = false) :=
  (join (f27 v hf) (step3_1 (c42 v hf) (opposite (f13 v hf)) (opposite (f8 v hf))))

private theorem f30 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 550 = false) :=
  (step3_1 (c44 v hf) (opposite (f15 v hf)) (opposite (f14 v hf)))

private theorem f31 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 534 = true) :=
  (step4_3 (c60 v hf) (opposite (f10 v hf)) (opposite (f11 v hf)) (opposite (f18 v hf)))

private theorem f32 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 224 (v 761 = true) :=
  (step3_2 (c113 v hf) (opposite (f7 v hf)) (opposite (f18 v hf)))

private theorem f33 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 847 = true) :=
  (step4_3 (c128 v hf) (opposite (f17 v hf)) (opposite (f11 v hf)) (opposite (f18 v hf)))

private theorem f34 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 883 = true) :=
  (step4_3 (c138 v hf) (opposite (f10 v hf)) (opposite (f11 v hf)) (opposite (f18 v hf)))

private theorem f35 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 913 = true) :=
  (step3_2 (c140 v hf) (opposite (f11 v hf)) (opposite (f18 v hf)))

private theorem f36 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 490 = false) :=
  (step3_1 (c9 v hf) (opposite (f20 v hf)) (opposite (f21 v hf)))

private theorem f37 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 489 = false) :=
  (step3_0 (c10 v hf) (opposite (f36 v hf)) (opposite (f15 v hf)))

private theorem f38 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 530 = true) :=
  (step3_0 (c14 v hf) (opposite (f31 v hf)) (opposite (f30 v hf)))

private theorem f39 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 321 = false) :=
  (step3_0 (c37 v hf) (opposite (f31 v hf)) (opposite (f14 v hf)))

private theorem f40 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 376 = false) :=
  (step3_0 (c40 v hf) (opposite (f31 v hf)) (opposite (f14 v hf)))

private theorem f41 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 559 = false) :=
  (step3_2 (c43 v hf) (opposite (f31 v hf)) (opposite (f14 v hf)))

private theorem f42 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 224 (v 760 = false) :=
  (step2_0 (c109 v hf) (opposite (f32 v hf)))

private theorem f43 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 846 = false) :=
  (step2_0 (c126 v hf) (opposite (f33 v hf)))

private theorem f44 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 430 = false) :=
  (step2_0 (c127 v hf) (opposite (f43 v hf)))

private theorem f45 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 882 = false) :=
  (step2_0 (c136 v hf) (opposite (f34 v hf)))

private theorem f46 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 466 = false) :=
  (step2_0 (c137 v hf) (opposite (f45 v hf)))

private theorem f47 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 912 = false) :=
  (step2_0 (c139 v hf) (opposite (f35 v hf)))

private theorem f48 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 484 = false) :=
  (step3_0 (c141 v hf) (opposite (f38 v hf)) (opposite (f47 v hf)))

private theorem f49 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 320 = false) :=
  (step3_0 (c3 v hf) (opposite (f39 v hf)) (opposite (f38 v hf)))

private theorem f50 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 375 = false) :=
  (step3_0 (c4 v hf) (opposite (f40 v hf)) (opposite (f38 v hf)))

private theorem f51 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 467 = false) :=
  (step3_1 (c7 v hf) (opposite (f46 v hf)) (opposite (f30 v hf)))

private theorem f52 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 505 = false) :=
  (step3_0 (c12 v hf) (opposite (f18 v hf)) (opposite (f38 v hf)))

private theorem f53 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 224 (v 757 = true) :=
  (step3_2 (c102 v hf) (opposite (f7 v hf)) (opposite (f52 v hf)))

private theorem f54 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 843 = true) :=
  (step4_3 (c125 v hf) (opposite (f17 v hf)) (opposite (f11 v hf)) (opposite (f52 v hf)))

private theorem f55 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 224 (v 756 = false) :=
  (step2_0 (c99 v hf) (opposite (f53 v hf)))

private theorem f56 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 842 = false) :=
  (step2_0 (c123 v hf) (opposite (f54 v hf)))

private theorem f57 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 399 = false) :=
  (step2_0 (c124 v hf) (opposite (f56 v hf)))

private theorem f58 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 50 = true) :=
  (step4_0 (c53 v hf) (opposite (f57 v hf)) (opposite (f46 v hf)) (opposite (f30 v hf)))

private theorem f59 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 141 = true) :=
  (step4_0 (c54 v hf) (opposite (f57 v hf)) (opposite (f46 v hf)) (opposite (f30 v hf)))

private theorem f60 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 219 = true) :=
  (step4_0 (c55 v hf) (opposite (f57 v hf)) (opposite (f46 v hf)) (opposite (f30 v hf)))

private theorem f61 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 285 = true) :=
  (step4_0 (c56 v hf) (opposite (f57 v hf)) (opposite (f46 v hf)) (opposite (f30 v hf)))

private theorem f62 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 340 = true) :=
  (step4_0 (c57 v hf) (opposite (f57 v hf)) (opposite (f46 v hf)) (opposite (f30 v hf)))

private theorem f63 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 557 = true) :=
  (step4_3 (c58 v hf) (opposite (f57 v hf)) (opposite (f46 v hf)) (opposite (f30 v hf)))

private theorem f64 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 553 = true) :=
  (step4_2 (c59 v hf) (opposite (f57 v hf)) (opposite (f51 v hf)) (opposite (f41 v hf)))

private theorem f65 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 582 = true) :=
  (step2_1 (c62 v hf) (opposite (f58 v hf)))

private theorem f66 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 584 = true) :=
  (step3_2 (c69 v hf) (opposite (f58 v hf)) (opposite (f12 v hf)))

private theorem f67 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 692 = true) :=
  (step3_2 (c82 v hf) (opposite (f60 v hf)) (opposite (f12 v hf)))

private theorem f68 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 976 = true) :=
  (step3_2 (c151 v hf) (opposite (f31 v hf)) (opposite (f63 v hf)))

private theorem f69 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 3 = false) :=
  (step3_0 (c17 v hf) (opposite (f59 v hf)) (opposite (f12 v hf)))

private theorem f70 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 16 = false) :=
  (step3_0 (c18 v hf) (opposite (f60 v hf)) (opposite (f12 v hf)))

private theorem f71 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 28 = false) :=
  (step3_0 (c19 v hf) (opposite (f61 v hf)) (opposite (f12 v hf)))

private theorem f72 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 39 = false) :=
  (step3_0 (c20 v hf) (opposite (f62 v hf)) (opposite (f12 v hf)))

private theorem f73 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 107 = false) :=
  (step3_0 (c25 v hf) (opposite (f60 v hf)) (opposite (f12 v hf)))

private theorem f74 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 197 = false) :=
  (step3_0 (c30 v hf) (opposite (f61 v hf)) (opposite (f12 v hf)))

private theorem f75 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 208 = false) :=
  (step3_0 (c31 v hf) (opposite (f62 v hf)) (opposite (f12 v hf)))

private theorem f76 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 260 (v 292 = true) :=
  (step4_3 (c45 v hf) (opposite (f16 v hf)) (opposite (f4 v hf)) (opposite (f74 v hf)))

private theorem f77 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 146 = true) :=
  (step4_1 (c48 v hf) (opposite (f69 v hf)) (opposite (f44 v hf)) (opposite (f30 v hf)))

private theorem f78 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 224 = true) :=
  (step4_1 (c49 v hf) (opposite (f70 v hf)) (opposite (f44 v hf)) (opposite (f30 v hf)))

private theorem f79 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 290 = true) :=
  (step4_1 (c51 v hf) (opposite (f71 v hf)) (opposite (f44 v hf)) (opposite (f30 v hf)))

private theorem f80 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 345 = true) :=
  (step4_1 (c52 v hf) (opposite (f72 v hf)) (opposite (f44 v hf)) (opposite (f30 v hf)))

private theorem f81 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 583 = false) :=
  (step2_1 (c61 v hf) (opposite (f65 v hf)))

private theorem f82 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 260 (v 198 = true) :=
  (step4_2 (c63 v hf) (opposite (f16 v hf)) (opposite (f4 v hf)) (opposite (f81 v hf)))

private theorem f83 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 585 = false) :=
  (step2_1 (c65 v hf) (opposite (f66 v hf)))

private theorem f84 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 109 = true) :=
  (step3_1 (c66 v hf) (opposite (f16 v hf)) (opposite (f83 v hf)))

private theorem f85 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 214 (v 15 = true) :=
  (step3_0 (c68 v hf) (opposite (f2 v hf)) (opposite (f83 v hf)))

private theorem f86 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 658 = true) :=
  (step2_1 (c78 v hf) (opposite (f77 v hf)))

private theorem f87 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 693 = false) :=
  (step2_1 (c80 v hf) (opposite (f67 v hf)))

private theorem f88 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 710 = true) :=
  (step2_1 (c88 v hf) (opposite (f78 v hf)))

private theorem f89 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 758 = true) :=
  (step2_1 (c104 v hf) (opposite (f79 v hf)))

private theorem f90 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 260 (v 766 = true) :=
  (step2_1 (c115 v hf) (opposite (f76 v hf)))

private theorem f91 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 802 = true) :=
  (step2_1 (c118 v hf) (opposite (f80 v hf)))

private theorem f92 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 977 = false) :=
  (step2_1 (c149 v hf) (opposite (f68 v hf)))

private theorem f93 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 128 (v 528 = true) :=
  (step3_0 (c150 v hf) (opposite (f9 v hf)) (opposite (f92 v hf)))

private theorem f94 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 95 (v 549 = true) :=
  (join (f8 v hf) (step3_1 (c150 v hf) (opposite (f29 v hf)) (opposite (f92 v hf))))

private theorem f95 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 659 = false) :=
  (step2_1 (c74 v hf) (opposite (f86 v hf)))

private theorem f96 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 160 = true) :=
  (step4_0 (c79 v hf) (opposite (f11 v hf)) (opposite (f52 v hf)) (opposite (f95 v hf)))

private theorem f97 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 711 = false) :=
  (step2_1 (c84 v hf) (opposite (f88 v hf)))

private theorem f98 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 214 (v 360 = true) :=
  (step4_1 (c89 v hf) (opposite (f2 v hf)) (opposite (f48 v hf)) (opposite (f97 v hf)))

private theorem f99 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 214 (v 361 = true) :=
  (step4_1 (c90 v hf) (opposite (f2 v hf)) (opposite (f37 v hf)) (opposite (f97 v hf)))

private theorem f100 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 504 (v 211 = true) :=
  (step4_0 (c91 v hf) (opposite (f5 v hf)) (opposite (f52 v hf)) (opposite (f97 v hf)))

private theorem f101 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 238 = true) :=
  (step4_0 (c92 v hf) (opposite (f11 v hf)) (opposite (f52 v hf)) (opposite (f97 v hf)))

private theorem f102 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 759 = false) :=
  (step2_1 (c100 v hf) (opposite (f89 v hf)))

private theorem f103 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 504 (v 277 = true) :=
  (step4_0 (c105 v hf) (opposite (f5 v hf)) (opposite (f52 v hf)) (opposite (f102 v hf)))

private theorem f104 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 7 (v 368 = true) :=
  (step4_1 (c106 v hf) (opposite (f25 v hf)) (opposite (f22 v hf)) (opposite (f102 v hf)))

private theorem f105 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 304 = true) :=
  (step4_0 (c108 v hf) (opposite (f11 v hf)) (opposite (f52 v hf)) (opposite (f102 v hf)))

private theorem f106 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 260 (v 767 = false) :=
  (step2_1 (c114 v hf) (opposite (f90 v hf)))

private theorem f107 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 260 (v 299 = true) :=
  (step4_0 (c116 v hf) (opposite (f46 v hf)) (opposite (f30 v hf)) (opposite (f106 v hf)))

private theorem f108 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 803 = false) :=
  (step2_1 (c117 v hf) (opposite (f91 v hf)))

private theorem f109 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 359 = true) :=
  (step4_0 (c119 v hf) (opposite (f11 v hf)) (opposite (f52 v hf)) (opposite (f108 v hf)))

private theorem f110 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 110 = true) :=
  (step3_1 (c0 v hf) (opposite (f84 v hf)) (opposite (f96 v hf)))

private theorem f111 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 7 (v 132 = false) :=
  (step3_0 (c1 v hf) (opposite (f24 v hf)) (opposite (f96 v hf)))

private theorem f112 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 7 (v 276 = false) :=
  (step3_0 (c2 v hf) (opposite (f25 v hf)) (opposite (f105 v hf)))

private theorem f113 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 248 (v 196 = false) :=
  (step3_1 (c21 v hf) (opposite (f3 v hf)) (opposite (f103 v hf)))

private theorem f114 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 250 (v 199 = false) :=
  (step3_1 (c23 v hf) (opposite (f3 v hf)) (opposite (f105 v hf)))

private theorem f115 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 41 (v 106 = false) :=
  (step3_0 (c24 v hf) (opposite (f1 v hf)) (opposite (f109 v hf)))

private theorem f116 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 477 = false) :=
  (step3_2 (c26 v hf) (opposite (f84 v hf)) (opposite (f101 v hf)))

private theorem f117 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 246 = false) :=
  (step3_1 (c27 v hf) (opposite (f110 v hf)) (opposite (f13 v hf)))

private theorem f118 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 7 (v 513 = false) :=
  (step3_1 (c39 v hf) (opposite (f104 v hf)) (opposite (f94 v hf)))

private theorem f119 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 41 (v 347 = true) :=
  (step4_3 (c46 v hf) (opposite (f16 v hf)) (opposite (f115 v hf)) (opposite (f75 v hf)))

private theorem f120 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 41 (v 209 = true) :=
  (step4_2 (c64 v hf) (opposite (f16 v hf)) (opposite (f115 v hf)) (opposite (f81 v hf)))

private theorem f121 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 7 (v 2 = true) :=
  (step3_0 (c67 v hf) (opposite (f111 v hf)) (opposite (f83 v hf)))

private theorem f122 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 208 (v 588 = true) :=
  (step3_2 (c72 v hf) (opposite (f85 v hf)) (opposite (f100 v hf)))

private theorem f123 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 7 (v 196 = true) :=
  (step3_0 (c81 v hf) (opposite (f112 v hf)) (opposite (f87 v hf)))

private theorem f124 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 248 (v 276 = true) :=
  (step3_1 (c81 v hf) (opposite (f113 v hf)) (opposite (f87 v hf)))

private theorem f125 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 260 (v 708 = true) :=
  (step3_2 (c85 v hf) (opposite (f82 v hf)) (opposite (f107 v hf)))

private theorem f126 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 709 = true) :=
  (step3_2 (c87 v hf) (opposite (f117 v hf)) (opposite (f52 v hf)))

private theorem f127 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 224 (v 362 = false) :=
  (step3_1 (c101 v hf) (opposite (f124 v hf)) (opposite (f55 v hf)))

private theorem f128 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 224 (v 363 = false) :=
  (step3_1 (c110 v hf) (opposite (f124 v hf)) (opposite (f42 v hf)))

private theorem f129 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 41 (v 810 = true) :=
  (step2_1 (c121 v hf) (opposite (f119 v hf)))

private theorem f130 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 7 (v 855 = true) :=
  (step4_3 (c131 v hf) (opposite (f17 v hf)) (opposite (f116 v hf)) (opposite (f118 v hf)))

private theorem f131 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 7 (v 921 = true) :=
  (step3_2 (c143 v hf) (opposite (f116 v hf)) (opposite (f118 v hf)))

private theorem f132 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 406 = false) :=
  (step3_1 (c6 v hf) (opposite (f17 v hf)) (opposite (f116 v hf)))

private theorem f133 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 2 (v 278 = false) :=
  (step3_2 (c22 v hf) (opposite (f3 v hf)) (opposite (f123 v hf)))

private theorem f134 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 208 (v 483 = false) :=
  (step3_2 (c32 v hf) (opposite (f124 v hf)) (opposite (f98 v hf)))

private theorem f135 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 208 (v 492 = false) :=
  (step3_2 (c33 v hf) (opposite (f124 v hf)) (opposite (f99 v hf)))

private theorem f136 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 208 (v 589 = false) :=
  (step2_1 (c70 v hf) (opposite (f122 v hf)))

private theorem f137 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 16 (v 1 = true) :=
  (step3_0 (c71 v hf) (opposite (f23 v hf)) (opposite (f136 v hf)))

private theorem f138 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 708 = false) :=
  (step2_0 (c83 v hf) (opposite (f126 v hf)))

private theorem f139 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 260 (v 709 = false) :=
  (step2_1 (c83 v hf) (opposite (f125 v hf)))

private theorem f140 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 260 (v 198 = false) :=
  (step3_0 (c85 v hf) (opposite (f107 v hf)) (opposite (f138 v hf)))

private theorem f142 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 41 (v 354 = false) :=
  (step3_1 (c86 v hf) (opposite (f120 v hf)) (opposite (f138 v hf)))

private theorem f143 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 260 (v 246 = true) :=
  (step3_0 (c87 v hf) (opposite (f52 v hf)) (opposite (f139 v hf)))

private theorem f145 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 2 (v 374 = true) :=
  (step4_1 (c107 v hf) (opposite (f133 v hf)) (opposite (f28 v hf)) (opposite (f102 v hf)))

private theorem f146 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 226 (v 761 = true) :=
  (join (f32 v hf) (step3_2 (c111 v hf) (opposite (f133 v hf)) (opposite (f40 v hf))))

private theorem f150 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 41 (v 811 = false) :=
  (step2_1 (c120 v hf) (opposite (f129 v hf)))

private theorem f151 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 41 (v 354 = true) :=
  (step4_0 (c122 v hf) (opposite (f46 v hf)) (opposite (f30 v hf)) (opposite (f150 v hf)))

private theorem f154 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 41 (v 811 = true) :=
  (step4_3 (c122 v hf) (opposite (f142 v hf)) (opposite (f46 v hf)) (opposite (f30 v hf)))

private theorem f155 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 7 (v 854 = false) :=
  (step2_0 (c129 v hf) (opposite (f130 v hf)))

private theorem f156 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 7 (v 437 = false) :=
  (step2_0 (c130 v hf) (opposite (f155 v hf)))

private theorem f157 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 87 (v 855 = true) :=
  (join (f130 v hf) (step4_3 (c132 v hf) (opposite (f19 v hf)) (opposite (f134 v hf)) (opposite (f29 v hf))))

private theorem f158 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 128 (v 859 = true) :=
  (step4_3 (c135 v hf) (opposite (f132 v hf)) (opposite (f135 v hf)) (opposite (f9 v hf)))

private theorem f160 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 7 (v 920 = false) :=
  (step2_0 (c142 v hf) (opposite (f131 v hf)))

private theorem f161 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 87 (v 921 = true) :=
  (join (f131 v hf) (step3_2 (c144 v hf) (opposite (f134 v hf)) (opposite (f29 v hf))))

private theorem f162 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 7 (v 495 = false) :=
  (step3_0 (c145 v hf) (opposite (f64 v hf)) (opposite (f160 v hf)))

private theorem f163 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 128 (v 925 = true) :=
  (step3_2 (c147 v hf) (opposite (f135 v hf)) (opposite (f9 v hf)))

private theorem f167 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 2 (v 134 = false) :=
  (step3_1 (c16 v hf) (opposite (f121 v hf)) (opposite (f145 v hf)))

private theorem f168 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 260 (v 110 = false) :=
  (step3_0 (c27 v hf) (opposite (f143 v hf)) (opposite (f13 v hf)))

private theorem f172 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 7 (v 226 = true) :=
  (step4_1 (c50 v hf) (opposite (f70 v hf)) (opposite (f156 v hf)) (opposite (f41 v hf)))

private theorem f175 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 260 (v 0 = true) :=
  (step4_0 (c63 v hf) (opposite (f4 v hf)) (opposite (f140 v hf)) (opposite (f81 v hf)))

private theorem f176 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 510 (v 105 = true) :=
  (join (f3 v hf) (step4_1 (c63 v hf) (opposite (f16 v hf)) (opposite (f140 v hf)) (opposite (f81 v hf))))

private theorem f178 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 2 (v 657 = true) :=
  (step3_2 (c77 v hf) (opposite (f167 v hf)) (opposite (f50 v hf)))

private theorem f180 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 301 (v 708 = true) :=
  (join (f125 v hf) (step3_2 (c86 v hf) (opposite (f120 v hf)) (opposite (f151 v hf))))

private theorem f181 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 7 (v 718 = true) :=
  (step2_1 (c94 v hf) (opposite (f172 v hf)))

private theorem f182 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 226 (v 760 = false) :=
  (join (f42 v hf) (step2_0 (c109 v hf) (opposite (f146 v hf))))

private theorem f185 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 41 (v 810 = false) :=
  (step2_0 (c120 v hf) (opposite (f154 v hf)))

private theorem f186 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 41 (v 347 = false) :=
  (step2_0 (c121 v hf) (opposite (f185 v hf)))

private theorem f187 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 87 (v 854 = false) :=
  (join (f155 v hf) (step2_0 (c129 v hf) (opposite (f157 v hf))))

private theorem f188 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 87 (v 437 = false) :=
  (join (f156 v hf) (step2_0 (c130 v hf) (opposite (f187 v hf))))

private theorem f189 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 128 (v 858 = false) :=
  (step2_0 (c133 v hf) (opposite (f158 v hf)))

private theorem f190 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 128 (v 438 = false) :=
  (step2_0 (c134 v hf) (opposite (f189 v hf)))

private theorem f195 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 87 (v 920 = false) :=
  (join (f160 v hf) (step2_0 (c142 v hf) (opposite (f161 v hf))))

private theorem f196 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 87 (v 495 = false) :=
  (join (f162 v hf) (step3_0 (c145 v hf) (opposite (f64 v hf)) (opposite (f195 v hf))))

private theorem f197 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 128 (v 924 = false) :=
  (step2_0 (c146 v hf) (opposite (f163 v hf)))

private theorem f198 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 128 (v 498 = false) :=
  (step3_0 (c148 v hf) (opposite (f63 v hf)) (opposite (f197 v hf)))

private theorem f199 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 260 (v 109 = false) :=
  (step3_0 (c0 v hf) (opposite (f168 v hf)) (opposite (f96 v hf)))

private theorem f201 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 504 (v 196 = false) :=
  (join (f113 v hf) (step3_1 (c21 v hf) (opposite (f176 v hf)) (opposite (f103 v hf))))

private theorem f202 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 6 (v 278 = false) :=
  (join (f133 v hf) (step3_2 (c22 v hf) (opposite (f176 v hf)) (opposite (f123 v hf))))

private theorem f203 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 510 (v 199 = false) :=
  (join (f114 v hf) (step3_1 (c23 v hf) (opposite (f176 v hf)) (opposite (f105 v hf))))

private theorem f205 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 301 (v 0 = true) :=
  (join (f175 v hf) (step4_0 (c46 v hf) (opposite (f115 v hf)) (opposite (f75 v hf)) (opposite (f186 v hf))))

private theorem f206 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 41 (v 106 = true) :=
  (step4_1 (c46 v hf) (opposite (f16 v hf)) (opposite (f75 v hf)) (opposite (f186 v hf)))

private theorem f208 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 135 (v 226 = true) :=
  (join (f172 v hf) (step4_2 (c47 v hf) (opposite (f16 v hf)) (opposite (f73 v hf)) (opposite (f190 v hf))))

private theorem f209 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 215 (v 226 = true) :=
  (join (f208 v hf) (step4_1 (c50 v hf) (opposite (f70 v hf)) (opposite (f188 v hf)) (opposite (f41 v hf))))

private theorem f214 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 2 (v 656 = false) :=
  (step2_0 (c73 v hf) (opposite (f178 v hf)))

private theorem f215 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 2 (v 241 = false) :=
  (step3_1 (c75 v hf) (opposite (f84 v hf)) (opposite (f214 v hf)))

private theorem f217 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 504 (v 276 = true) :=
  (join (f124 v hf) (step3_1 (c81 v hf) (opposite (f201 v hf)) (opposite (f87 v hf))))

private theorem f218 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 301 (v 709 = false) :=
  (join (f139 v hf) (step2_1 (c83 v hf) (opposite (f180 v hf))))

private theorem f219 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 301 (v 246 = true) :=
  (join (f143 v hf) (step3_0 (c87 v hf) (opposite (f52 v hf)) (opposite (f218 v hf))))

private theorem f221 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 7 (v 719 = false) :=
  (step2_1 (c93 v hf) (opposite (f181 v hf)))

private theorem f222 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 215 (v 718 = true) :=
  (join (f181 v hf) (step2_1 (c94 v hf) (opposite (f209 v hf))))

private theorem f223 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 6 (v 307 = true) :=
  (step4_1 (c95 v hf) (opposite (f203 v hf)) (opposite (f196 v hf)) (opposite (f221 v hf)))

private theorem f224 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 6 (v 362 = true) :=
  (step4_1 (c96 v hf) (opposite (f2 v hf)) (opposite (f196 v hf)) (opposite (f221 v hf)))

private theorem f225 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 64 (v 719 = true) :=
  (step4_3 (c96 v hf) (opposite (f2 v hf)) (opposite (f127 v hf)) (opposite (f196 v hf)))

private theorem f226 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 192 (v 719 = true) :=
  (join (f225 v hf) (step4_3 (c97 v hf) (opposite (f2 v hf)) (opposite (f128 v hf)) (opposite (f198 v hf))))

private theorem f227 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 2 (v 494 = true) :=
  (step4_1 (c98 v hf) (opposite (f215 v hf)) (opposite (f30 v hf)) (opposite (f221 v hf)))

private theorem f228 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 6 (v 374 = true) :=
  (join (f145 v hf) (step4_1 (c107 v hf) (opposite (f202 v hf)) (opposite (f28 v hf)) (opposite (f102 v hf))))

private theorem f229 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 230 (v 761 = true) :=
  (join (f146 v hf) (step3_2 (c111 v hf) (opposite (f202 v hf)) (opposite (f40 v hf))))

private theorem f230 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 2 (v 307 = false) :=
  (step3_0 (c112 v hf) (opposite (f227 v hf)) (opposite (f182 v hf)))

private theorem f231 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 2 (v 494 = false) :=
  (step3_1 (c112 v hf) (opposite (f223 v hf)) (opposite (f182 v hf)))

private theorem f232 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 2 (v 760 = true) :=
  (step3_2 (c112 v hf) (opposite (f223 v hf)) (opposite (f227 v hf)))

private theorem f235 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 6 (v 134 = false) :=
  (join (f167 v hf) (step3_1 (c16 v hf) (opposite (f121 v hf)) (opposite (f228 v hf))))

private theorem f236 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 255 (v 210 = false) :=
  (join (f2 v hf) (step3_1 (c24 v hf) (opposite (f206 v hf)) (opposite (f109 v hf))))

private theorem f238 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 301 (v 110 = false) :=
  (join (f168 v hf) (step3_0 (c27 v hf) (opposite (f219 v hf)) (opposite (f13 v hf))))

private theorem f249 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 255 (v 15 = true) :=
  (join (f85 v hf) (step3_0 (c68 v hf) (opposite (f236 v hf)) (opposite (f83 v hf))))

private theorem f250 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 248 (v 588 = true) :=
  (join (f122 v hf) (step3_2 (c72 v hf) (opposite (f249 v hf)) (opposite (f100 v hf))))

private theorem f252 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 6 (v 657 = true) :=
  (join (f178 v hf) (step3_2 (c77 v hf) (opposite (f235 v hf)) (opposite (f50 v hf))))

private theorem f254 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 255 (v 360 = true) :=
  (join (f98 v hf) (step4_1 (c89 v hf) (opposite (f236 v hf)) (opposite (f48 v hf)) (opposite (f97 v hf))))

private theorem f255 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 255 (v 361 = true) :=
  (join (f99 v hf) (step4_1 (c90 v hf) (opposite (f236 v hf)) (opposite (f37 v hf)) (opposite (f97 v hf))))

private theorem f256 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 192 (v 718 = false) :=
  (step2_0 (c93 v hf) (opposite (f226 v hf)))

private theorem f257 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 215 (v 719 = false) :=
  (join (f221 v hf) (step2_1 (c93 v hf) (opposite (f222 v hf))))

private theorem f258 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 192 (v 226 = false) :=
  (step2_0 (c94 v hf) (opposite (f256 v hf)))

private theorem f260 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 86 (v 307 = true) :=
  (join (f223 v hf) (step4_1 (c95 v hf) (opposite (f203 v hf)) (opposite (f196 v hf)) (opposite (f257 v hf))))

private theorem f261 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 2 (v 495 = true) :=
  (step4_2 (c95 v hf) (opposite (f203 v hf)) (opposite (f230 v hf)) (opposite (f257 v hf)))

private theorem f263 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 105 (v 210 = true) :=
  (join (f1 v hf) (step4_0 (c96 v hf) (opposite (f127 v hf)) (opposite (f196 v hf)) (opposite (f257 v hf))))

private theorem f264 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 87 (v 362 = true) :=
  (join (f224 v hf) (step4_1 (c96 v hf) (opposite (f236 v hf)) (opposite (f196 v hf)) (opposite (f257 v hf))))

private theorem f265 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 194 (v 495 = true) :=
  (join (f261 v hf) (step4_2 (c96 v hf) (opposite (f236 v hf)) (opposite (f127 v hf)) (opposite (f257 v hf))))

private theorem f266 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 233 (v 210 = true) :=
  (join (f263 v hf) (step4_0 (c97 v hf) (opposite (f128 v hf)) (opposite (f198 v hf)) (opposite (f257 v hf))))

private theorem f269 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 2 (v 241 = true) :=
  (step4_0 (c98 v hf) (opposite (f231 v hf)) (opposite (f30 v hf)) (opposite (f257 v hf)))

private theorem f272 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 80 (v 756 = true) :=
  (step3_2 (c101 v hf) (opposite (f217 v hf)) (opposite (f264 v hf)))

private theorem f273 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 230 (v 760 = false) :=
  (join (f182 v hf) (step2_0 (c109 v hf) (opposite (f229 v hf))))

private theorem f274 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 2 (v 761 = false) :=
  (step2_1 (c109 v hf) (opposite (f232 v hf)))

private theorem f277 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 2 (v 278 = true) :=
  (step3_0 (c111 v hf) (opposite (f40 v hf)) (opposite (f274 v hf)))

private theorem f279 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 70 (v 494 = false) :=
  (join (f231 v hf) (step3_1 (c112 v hf) (opposite (f260 v hf)) (opposite (f273 v hf))))

private theorem f280 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 26 (v 312 = true) :=
  (join (f6 v hf) (step3_0 (c113 v hf) (opposite (f18 v hf)) (opposite (f274 v hf))))

private theorem f284 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 194 (v 920 = true) :=
  (step3_2 (c145 v hf) (opposite (f265 v hf)) (opposite (f64 v hf)))

private theorem f287 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 301 (v 109 = false) :=
  (join (f199 v hf) (step3_0 (c0 v hf) (opposite (f238 v hf)) (opposite (f96 v hf))))

private theorem f290 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 506 (v 196 = false) :=
  (join (f201 v hf) (step3_1 (c22 v hf) (opposite (f176 v hf)) (opposite (f277 v hf))))

private theorem f292 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 233 (v 106 = false) :=
  (join (f115 v hf) (step3_0 (c24 v hf) (opposite (f266 v hf)) (opposite (f109 v hf))))

private theorem f293 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 26 (v 122 = false) :=
  (join (f23 v hf) (step3_0 (c28 v hf) (opposite (f280 v hf)) (opposite (f13 v hf))))

private theorem f294 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 248 (v 483 = false) :=
  (join (f134 v hf) (step3_2 (c32 v hf) (opposite (f217 v hf)) (opposite (f254 v hf))))

private theorem f295 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 248 (v 492 = false) :=
  (join (f135 v hf) (step3_2 (c33 v hf) (opposite (f217 v hf)) (opposite (f255 v hf))))

private theorem f296 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 86 (v 494 = false) :=
  (join (f279 v hf) (step3_2 (c34 v hf) (opposite (f217 v hf)) (opposite (f264 v hf))))

private theorem f302 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 429 (v 0 = true) :=
  (join (f205 v hf) (step4_0 (c47 v hf) (opposite (f73 v hf)) (opposite (f258 v hf)) (opposite (f190 v hf))))

private theorem f304 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 192 (v 438 = true) :=
  (step4_3 (c47 v hf) (opposite (f16 v hf)) (opposite (f73 v hf)) (opposite (f258 v hf)))

private theorem f320 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 233 (v 209 = true) :=
  (join (f120 v hf) (step4_2 (c64 v hf) (opposite (f16 v hf)) (opposite (f292 v hf)) (opposite (f81 v hf))))

private theorem f322 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 248 (v 589 = false) :=
  (join (f136 v hf) (step2_1 (c70 v hf) (opposite (f250 v hf))))

private theorem f323 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 24 (v 1 = true) :=
  (join (f137 v hf) (step3_0 (c71 v hf) (opposite (f293 v hf)) (opposite (f322 v hf))))

private theorem f324 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 6 (v 656 = false) :=
  (join (f214 v hf) (step2_0 (c73 v hf) (opposite (f252 v hf))))

private theorem f325 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 303 (v 109 = false) :=
  (join (f287 v hf) (step3_0 (c75 v hf) (opposite (f269 v hf)) (opposite (f324 v hf))))

private theorem f330 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 506 (v 276 = true) :=
  (join (f217 v hf) (step3_1 (c81 v hf) (opposite (f290 v hf)) (opposite (f87 v hf))))

private theorem f333 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 233 (v 354 = false) :=
  (join (f142 v hf) (step3_1 (c86 v hf) (opposite (f320 v hf)) (opposite (f138 v hf))))

private theorem f336 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 86 (v 241 = true) :=
  (join (f269 v hf) (step4_0 (c98 v hf) (opposite (f296 v hf)) (opposite (f30 v hf)) (opposite (f257 v hf))))

private theorem f339 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 80 (v 757 = false) :=
  (step2_1 (c99 v hf) (opposite (f272 v hf)))

private theorem f343 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 80 (v 319 = true) :=
  (step3_0 (c103 v hf) (opposite (f28 v hf)) (opposite (f339 v hf)))

private theorem f358 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 233 (v 811 = true) :=
  (join (f154 v hf) (step4_3 (c122 v hf) (opposite (f333 v hf)) (opposite (f46 v hf)) (opposite (f30 v hf))))

private theorem f365 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 192 (v 858 = true) :=
  (step2_1 (c134 v hf) (opposite (f304 v hf)))

private theorem f367 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 194 (v 921 = false) :=
  (step2_1 (c142 v hf) (opposite (f284 v hf)))

private theorem f368 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 2 (v 477 = true) :=
  (step3_0 (c143 v hf) (opposite (f118 v hf)) (opposite (f367 v hf)))

private theorem f369 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 194 (v 513 = true) :=
  (step3_1 (c143 v hf) (opposite (f116 v hf)) (opposite (f367 v hf)))

private theorem f370 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 66 (v 483 = true) :=
  (step3_0 (c144 v hf) (opposite (f29 v hf)) (opposite (f367 v hf)))

private theorem f371 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 192 (v 528 = true) :=
  (join (f93 v hf) (step3_1 (c144 v hf) (opposite (f294 v hf)) (opposite (f367 v hf))))

private theorem f382 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 16 (v 123 = false) :=
  (step3_1 (c15 v hf) (opposite (f323 v hf)) (opposite (f343 v hf)))

private theorem f393 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 66 (v 360 = false) :=
  (step3_1 (c32 v hf) (opposite (f330 v hf)) (opposite (f370 v hf)))

private theorem f396 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 250 (v 492 = false) :=
  (join (f295 v hf) (step3_2 (c33 v hf) (opposite (f330 v hf)) (opposite (f255 v hf))))

private theorem f403 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 130 (v 549 = false) :=
  (join (f9 v hf) (step3_2 (c39 v hf) (opposite (f104 v hf)) (opposite (f369 v hf))))

private theorem f404 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 194 (v 549 = false) :=
  (join (f403 v hf) (step3_2 (c42 v hf) (opposite (f13 v hf)) (opposite (f371 v hf))))

private theorem f418 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 431 (v 0 = true) :=
  (join (f302 v hf) (step3_0 (c66 v hf) (opposite (f325 v hf)) (opposite (f83 v hf))))

private theorem f425 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 22 (v 657 = true) :=
  (join (f252 v hf) (step3_2 (c76 v hf) (opposite (f382 v hf)) (opposite (f49 v hf))))

private theorem f433 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 235 (v 210 = true) :=
  (join (f266 v hf) (step4_0 (c89 v hf) (opposite (f393 v hf)) (opposite (f48 v hf)) (opposite (f97 v hf))))

private theorem f464 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 233 (v 810 = false) :=
  (join (f185 v hf) (step2_0 (c120 v hf) (opposite (f358 v hf))))

private theorem f466 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 233 (v 347 = false) :=
  (join (f186 v hf) (step2_0 (c121 v hf) (opposite (f464 v hf))))

private theorem f480 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 192 (v 859 = false) :=
  (step2_1 (c133 v hf) (opposite (f365 v hf)))

private theorem f482 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 192 (v 406 = true) :=
  (step4_0 (c135 v hf) (opposite (f396 v hf)) (opposite (f404 v hf)) (opposite (f480 v hf)))

private theorem f499 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 194 (v 477 = true) :=
  (join (f368 v hf) (step3_2 (c6 v hf) (opposite (f17 v hf)) (opposite (f482 v hf))))

private theorem f510 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 235 (v 106 = false) :=
  (join (f292 v hf) (step3_0 (c24 v hf) (opposite (f433 v hf)) (opposite (f109 v hf))))

private theorem f511 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 495 (v 109 = false) :=
  (join (f325 v hf) (step3_0 (c26 v hf) (opposite (f101 v hf)) (opposite (f499 v hf))))

private theorem f520 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 495 (v 0 = true) :=
  (join (f418 v hf) (step4_0 (c46 v hf) (opposite (f510 v hf)) (opposite (f75 v hf)) (opposite (f466 v hf))))

private theorem f540 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 22 (v 656 = false) :=
  (join (f324 v hf) (step2_0 (c73 v hf) (opposite (f425 v hf))))

private theorem f542 (v : Nat → Bool) (hf : Sat v) : AtRow (tree.row v) 511 (v 109 = false) :=
  (join (f511 v hf) (step3_0 (c75 v hf) (opposite (f336 v hf)) (opposite (f540 v hf))))

theorem refuted (v : Nat → Bool) (hf : Sat v) : False := by
  have bad : AtRow (tree.row v) 511 False := (join (clash (f16 v hf) (f520 v hf)) (clash (f542 v hf) (f84 v hf)))
  apply bad
  have h := tree.row_lt v
  have hb : (2^tree.count-1).testBit (tree.row v) = true := by simpa using h
  exact hb
end W40Staged
#print axioms W40Staged.refuted
