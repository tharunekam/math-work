import PCheck

namespace W40PackedBoardCase
open W40PackedBoard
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

def verified := check tree formula 1040 17


def finalState (n : Nat) (state : Board) : Bool :=
  let u := 2^tree.count-1
  (conflicts (run formula u n state) 1040 &&& u) == u

theorem beginState {s : Board} (h : seed tree 1040 = s) (tail : finalState 17 s = true) :
    verified = true := by simpa only [verified,check,← h,finalState] using tail

theorem advanceState {s t : Board} {n : Nat} (h : sweep formula (2^tree.count-1) s = t)
    (tail : finalState n t = true) : finalState (n+1) s = true := by
  simpa only [finalState,run,h] using tail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem accepted : verified = true := by
  apply beginState
  · conv => lhs; reduce
  iterate 17
    apply advanceState
    · conv => lhs; reduce
  decide +kernel

theorem refuted (v : Nat → Bool) : ¬ ∀ c ∈ formula, modelsClause v c :=
  check_sound tree formula 1040 17 accepted v
end W40PackedBoardCase
#print axioms W40PackedBoardCase.refuted
