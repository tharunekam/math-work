import ResidualCases

namespace Green17Bridge.Sparse

/-- Each constructor records the geometric origin of a clause or a literal of the cube. -/
inductive Origin where
  | red (j a : Nat)
  | blue (j a : Nat)
  | pair (j : Nat)
  | end277
  | end276
  | witness
  | guard (l : Literal Nat)

def Origin.clause : Origin → CNF.Clause Nat
  | .red j a => apClause 2 false a (j + 1)
  | .blue j a => apClause 16 true a (j + 1)
  | .pair j => pairClause (j + 1)
  | .end277 => [(277, false)]
  | .end276 => [(276, false)]
  | .witness => witnessClause
  | .guard l => [l]

def Origin.valid (cube : List (Literal Nat)) : Origin → Bool
  | .red j a => decide (j < 277 / 2 ∧ a < 278 - 2 * (j + 1))
  | .blue j a => decide (j < 277 / 16 ∧ a < 278 - 16 * (j + 1))
  | .pair j => decide (j < 139)
  | .end277 | .end276 | .witness => true
  | .guard l => cube.contains l

private theorem ap_mem (m j a : Nat) (b : Bool)
    (h : j < 277 / m ∧ a < 278 - m * (j + 1)) :
    apClause m b a (j + 1) ∈ apClauses m b :=
  List.mem_flatMap.mpr ⟨j, List.mem_range.mpr h.1,
    List.mem_map.mpr ⟨a, List.mem_range.mpr h.2, rfl⟩⟩

private theorem from_original (c : CNF.Clause Nat) (f : Nat → Bool)
    (hs : counterexampleCNF.eval f = true)
    (h : c ∈ apClauses 2 false ++ (apClauses 16 true ++ (pairClauses ++
      [[(277, false)], [(276, false)], witnessClause]))) : c.eval f = true := by
  exact (Array.all_eq_true_iff_forall_mem.mp hs) c (by simpa [counterexampleCNF] using h)

theorem Origin.satisfied (r : Origin) (cube : List (Literal Nat))
    (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hc : MatchesCube f cube) (hv : r.valid cube = true) :
    r.clause.eval f = true := by
  cases r with
  | red j a =>
    exact from_original _ f hs (List.mem_append.mpr (Or.inl
      (ap_mem 2 j a false (of_decide_eq_true hv))))
  | blue j a =>
    exact from_original _ f hs (List.mem_append.mpr (Or.inr
      (List.mem_append.mpr (Or.inl (ap_mem 16 j a true (of_decide_eq_true hv))))))
  | pair j =>
    have h : j < 139 := of_decide_eq_true hv
    apply from_original _ f hs
    apply List.mem_append.mpr; right
    apply List.mem_append.mpr; right
    apply List.mem_append.mpr; left
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr h, rfl⟩
  | end277 => exact from_original _ f hs (by simp [Origin.clause])
  | end276 => exact from_original _ f hs (by simp [Origin.clause])
  | witness => exact from_original _ f hs (by simp [Origin.clause])
  | guard l =>
    have h : l ∈ cube := by simpa [Origin.valid] using hv
    simp [Origin.clause, CNF.Clause.eval, hc l h]

def formula (rows : List Origin) : CNF Nat := ⟨(rows.map Origin.clause).toArray⟩

theorem exclude (rows : List Origin) (cube : List (Literal Nat))
    (trace : List RUP.Step) (provenance : rows.all (Origin.valid cube) = true)
    (checked : RUP.replay (formula rows).clauses trace = true)
    (f : Nat → Bool) (hs : counterexampleCNF.eval f = true) (hc : MatchesCube f cube) : False := by
  have hsat : (formula rows).eval f = true := by
    rw [CNF.eval, formula, List.all_toArray, List.all_eq_true]
    intro c hm
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
    exact r.satisfied cube f hs hc (List.all_eq_true.mp provenance r hr)
  have hu := RUP.sound (formula rows) trace checked f
  exact Bool.noConfusion (hsat.symm.trans hu)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def cube124 : List (Literal Nat) :=
  [(261, false), (262, false), (263, false), (264, false), (265, false), (266, false), (267, false), (268, false), (269, false), (270, false), (271, false), (272, false), (273, false), (274, false), (275, true), (258, true), (245, false), (243, true), (229, false), (232, false), (235, false), (244, false), (247, false), (250, false), (256, true), (205, false), (202, false), (217, false), (214, true), (221, false), (213, false), (225, true), (197, true), (181, false), (187, true), (226, false), (227, true), (171, false), (186, false), (191, false), (216, true), (168, false), (165, false), (166, false), (173, true), (222, true)]

def rows124 : List Origin :=
  [.red 0 143, .red 0 182, .red 1 141, .red 1 214, .red 1 223, .red 1 256, .red 2 219, .red 5 210,
    .red 6 183, .red 6 190, .red 8 164, .red 9 163, .red 9 177, .red 10 111, .red 10 134, .red 10 203,
    .red 12 201, .red 12 214, .red 12 230, .red 13 159, .red 14 167, .red 14 228, .red 15 182, .red 16 111,
    .red 16 156, .red 16 180, .red 16 197, .red 16 222, .red 16 241, .red 17 207, .red 18 178, .red 18 187,
    .red 18 237, .red 20 183, .red 22 197, .red 23 227, .red 25 164, .red 25 173, .red 26 129, .red 26 160,
    .red 26 173, .red 26 189, .red 27 117, .red 27 169, .red 27 187, .red 28 158, .red 28 185, .red 28 198,
    .red 29 167, .red 30 81, .red 30 194, .red 30 196, .red 31 211, .red 32 129, .red 32 183, .red 32 192,
    .red 33 148, .red 33 188, .red 34 152, .red 35 84, .red 37 97, .red 37 149, .red 37 182, .red 38 144,
    .red 39 142, .red 39 147, .red 40 115, .red 40 132, .red 40 143, .red 40 173, .red 41 141, .red 41 172,
    .red 41 174, .red 42 97, .red 42 130, .red 42 139, .red 43 99, .red 43 139, .red 43 170, .red 44 97,
    .red 45 151, .red 47 179, .red 48 124, .red 49 114, .red 49 143, .red 49 175, .red 50 112, .red 50 173,
    .red 51 121, .red 53 143, .red 55 131, .red 57 98, .red 58 138, .red 58 157, .red 60 121, .red 60 126,
    .red 60 136, .red 60 153, .red 63 97, .red 64 97, .red 68 114, .red 68 118, .red 69 103, .red 70 72,
    .red 71 39, .red 72 110, .red 73 108, .red 74 108, .red 77 119, .red 81 63, .red 82 90, .red 84 88,
    .red 86 69, .red 87 99, .red 95 24, .red 101 54, .blue 0 156, .blue 1 150, .blue 1 166, .blue 2 130,
    .blue 2 132, .blue 2 136, .blue 2 165, .blue 4 119, .blue 6 108, .blue 6 140, .blue 7 143, .blue 8 63,
    .blue 8 103, .blue 8 129, .blue 9 88, .blue 9 110, .blue 9 111, .blue 10 86, .blue 10 97, .blue 14 24,
    .pair 19, .pair 21, .pair 31, .pair 34, .pair 50, .pair 61, .pair 63, .pair 95,
    .guard (261, false), .guard (262, false), .guard (263, false), .guard (264, false), .guard (270, false), .guard (271, false), .guard (273, false), .guard (275, true),
    .guard (258, true), .guard (245, false), .guard (243, true), .guard (229, false), .guard (247, false), .guard (250, false), .guard (256, true), .guard (202, false),
    .guard (217, false), .guard (214, true), .guard (221, false), .guard (213, false), .guard (225, true), .guard (197, true), .guard (181, false), .guard (187, true),
    .guard (227, true), .guard (171, false), .guard (186, false), .guard (191, false), .guard (216, true), .guard (168, false), .guard (165, false), .guard (166, false),
    .guard (173, true), .guard (222, true)]

def trace124 : List RUP.Step :=
  [([(143, false), (182, false)], [177, 153, 112, 173, 152, 94, 168, 46, 20, 162, 40, 144, 159, 107, 166, 109, 75, 97, 165, 76, 178, 65, 57, 155, 81, 142, 103, 95, 176, 86, 69, 85, 160, 53, 63, 156, 137, 157, 129, 87, 44, 72, 31, 167, 122, 3, 59, 73, 47, 169, 52, 30, 4, 18, 90, 146, 134, 99, 100, 11, 175, 21, 174, 79, 170, 117, 92, 102, 91, 172, 17, 163, 27, 29, 145, 150, 133, 24, 93, 58, 23, 140, 22, 110, 104, 50, 111, 77, 43, 61, 1, 98, 26, 42, 128, 96, 131]),
   ([(143, false), (182, true)], [166, 159, 93, 168, 169, 66, 177, 176, 174, 162, 153, 79, 72, 173, 73, 141, 31, 26, 165, 69, 171, 178, 58, 56, 51, 52, 48, 119, 25, 175, 9, 17, 8, 7, 155, 22, 152, 33, 139, 70, 148, 151, 130, 143, 59, 142, 46, 40, 37, 118, 170, 13, 42, 10, 30, 164, 123, 54]),
   ([(143, false)], [179, 180]),
   ([(143, true)], [166, 152, 109, 177, 178, 83, 162, 68, 155, 81, 168, 20, 169, 49, 165, 86, 172, 38, 30, 45, 5, 27, 159, 28, 157, 70, 147, 150, 127, 153, 108, 173, 75, 71, 59, 12, 73, 47, 52, 4, 156, 18, 36, 146, 151, 135, 61, 93, 64, 66, 143, 98, 100, 175, 174, 170, 13, 26, 121, 39, 78, 62, 142, 106, 74, 40, 79, 9, 41, 8, 35, 19, 158, 6, 149, 132, 115, 89, 91, 99, 167, 17, 53, 163, 29, 145, 133, 105, 116, 113, 60, 114, 42, 34, 7, 138, 55, 148, 136, 84, 44, 82, 16, 161, 88, 137, 154, 101, 126, 2, 51, 124, 67, 97, 94, 31, 56, 32, 164, 125, 14, 80, 57, 176, 72, 120, 15]),
   ([], [181, 182])]

theorem origins124 : rows124.all (Origin.valid cube124) = true := by decide +kernel

/-- Derive each retained concrete clause from its semantic origin. -/
private theorem row144 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(143, false), (144, false), (145, false)] = true :=
  Origin.satisfied (.red 0 143) cube124 f hs hg (by decide +kernel)

private theorem row183 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(182, false), (183, false), (184, false)] = true :=
  Origin.satisfied (.red 0 182) cube124 f hs hg (by decide +kernel)

private theorem row418 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(141, false), (143, false), (145, false)] = true :=
  Origin.satisfied (.red 1 141) cube124 f hs hg (by decide +kernel)

private theorem row491 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(214, false), (216, false), (218, false)] = true :=
  Origin.satisfied (.red 1 214) cube124 f hs hg (by decide +kernel)

private theorem row500 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(223, false), (225, false), (227, false)] = true :=
  Origin.satisfied (.red 1 223) cube124 f hs hg (by decide +kernel)

private theorem row533 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(256, false), (258, false), (260, false)] = true :=
  Origin.satisfied (.red 1 256) cube124 f hs hg (by decide +kernel)

private theorem row770 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(219, false), (222, false), (225, false)] = true :=
  Origin.satisfied (.red 2 219) cube124 f hs hg (by decide +kernel)

private theorem row1571 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(210, false), (216, false), (222, false)] = true :=
  Origin.satisfied (.red 5 210) cube124 f hs hg (by decide +kernel)

private theorem row1810 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(183, false), (190, false), (197, false)] = true :=
  Origin.satisfied (.red 6 183) cube124 f hs hg (by decide +kernel)

private theorem row1817 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(190, false), (197, false), (204, false)] = true :=
  Origin.satisfied (.red 6 190) cube124 f hs hg (by decide +kernel)

private theorem row2317 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(164, false), (173, false), (182, false)] = true :=
  Origin.satisfied (.red 8 164) cube124 f hs hg (by decide +kernel)

private theorem row2576 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(163, false), (173, false), (183, false)] = true :=
  Origin.satisfied (.red 9 163) cube124 f hs hg (by decide +kernel)

private theorem row2590 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(177, false), (187, false), (197, false)] = true :=
  Origin.satisfied (.red 9 177) cube124 f hs hg (by decide +kernel)

private theorem row2782 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(111, false), (122, false), (133, false)] = true :=
  Origin.satisfied (.red 10 111) cube124 f hs hg (by decide +kernel)

private theorem row2805 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(134, false), (145, false), (156, false)] = true :=
  Origin.satisfied (.red 10 134) cube124 f hs hg (by decide +kernel)

private theorem row2874 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(203, false), (214, false), (225, false)] = true :=
  Origin.satisfied (.red 10 203) cube124 f hs hg (by decide +kernel)

private theorem row3382 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(201, false), (214, false), (227, false)] = true :=
  Origin.satisfied (.red 12 201) cube124 f hs hg (by decide +kernel)

private theorem row3395 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(214, false), (227, false), (240, false)] = true :=
  Origin.satisfied (.red 12 214) cube124 f hs hg (by decide +kernel)

private theorem row3411 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(230, false), (243, false), (256, false)] = true :=
  Origin.satisfied (.red 12 230) cube124 f hs hg (by decide +kernel)

private theorem row3592 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(159, false), (173, false), (187, false)] = true :=
  Origin.satisfied (.red 13 159) cube124 f hs hg (by decide +kernel)

private theorem row3850 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(167, false), (182, false), (197, false)] = true :=
  Origin.satisfied (.red 14 167) cube124 f hs hg (by decide +kernel)

private theorem row3911 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(228, false), (243, false), (258, false)] = true :=
  Origin.satisfied (.red 14 228) cube124 f hs hg (by decide +kernel)

private theorem row4113 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(182, false), (198, false), (214, false)] = true :=
  Origin.satisfied (.red 15 182) cube124 f hs hg (by decide +kernel)

private theorem row4288 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(111, false), (128, false), (145, false)] = true :=
  Origin.satisfied (.red 16 111) cube124 f hs hg (by decide +kernel)

private theorem row4333 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(156, false), (173, false), (190, false)] = true :=
  Origin.satisfied (.red 16 156) cube124 f hs hg (by decide +kernel)

private theorem row4357 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(180, false), (197, false), (214, false)] = true :=
  Origin.satisfied (.red 16 180) cube124 f hs hg (by decide +kernel)

private theorem row4374 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(197, false), (214, false), (231, false)] = true :=
  Origin.satisfied (.red 16 197) cube124 f hs hg (by decide +kernel)

private theorem row4399 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(222, false), (239, false), (256, false)] = true :=
  Origin.satisfied (.red 16 222) cube124 f hs hg (by decide +kernel)

private theorem row4418 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(241, false), (258, false), (275, false)] = true :=
  Origin.satisfied (.red 16 241) cube124 f hs hg (by decide +kernel)

private theorem row4628 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(207, false), (225, false), (243, false)] = true :=
  Origin.satisfied (.red 17 207) cube124 f hs hg (by decide +kernel)

private theorem row4841 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(178, false), (197, false), (216, false)] = true :=
  Origin.satisfied (.red 18 178) cube124 f hs hg (by decide +kernel)

private theorem row4850 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(187, false), (206, false), (225, false)] = true :=
  Origin.satisfied (.red 18 187) cube124 f hs hg (by decide +kernel)

private theorem row4900 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(237, false), (256, false), (275, false)] = true :=
  Origin.satisfied (.red 18 237) cube124 f hs hg (by decide +kernel)

private theorem row5324 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(183, false), (204, false), (225, false)] = true :=
  Origin.satisfied (.red 20 183) cube124 f hs hg (by decide +kernel)

private theorem row5808 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(197, false), (220, false), (243, false)] = true :=
  Origin.satisfied (.red 22 197) cube124 f hs hg (by decide +kernel)

private theorem row6070 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(227, false), (251, false), (275, false)] = true :=
  Origin.satisfied (.red 23 227) cube124 f hs hg (by decide +kernel)

private theorem row6465 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(164, false), (190, false), (216, false)] = true :=
  Origin.satisfied (.red 25 164) cube124 f hs hg (by decide +kernel)

private theorem row6474 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(173, false), (199, false), (225, false)] = true :=
  Origin.satisfied (.red 25 173) cube124 f hs hg (by decide +kernel)

private theorem row6656 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(129, false), (156, false), (183, false)] = true :=
  Origin.satisfied (.red 26 129) cube124 f hs hg (by decide +kernel)

private theorem row6687 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(160, false), (187, false), (214, false)] = true :=
  Origin.satisfied (.red 26 160) cube124 f hs hg (by decide +kernel)

private theorem row6700 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(173, false), (200, false), (227, false)] = true :=
  Origin.satisfied (.red 26 173) cube124 f hs hg (by decide +kernel)

private theorem row6716 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(189, false), (216, false), (243, false)] = true :=
  Origin.satisfied (.red 26 189) cube124 f hs hg (by decide +kernel)

private theorem row6868 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(117, false), (145, false), (173, false)] = true :=
  Origin.satisfied (.red 27 117) cube124 f hs hg (by decide +kernel)

private theorem row6920 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(169, false), (197, false), (225, false)] = true :=
  Origin.satisfied (.red 27 169) cube124 f hs hg (by decide +kernel)

private theorem row6938 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(187, false), (215, false), (243, false)] = true :=
  Origin.satisfied (.red 27 187) cube124 f hs hg (by decide +kernel)

private theorem row7131 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(158, false), (187, false), (216, false)] = true :=
  Origin.satisfied (.red 28 158) cube124 f hs hg (by decide +kernel)

private theorem row7158 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(185, false), (214, false), (243, false)] = true :=
  Origin.satisfied (.red 28 185) cube124 f hs hg (by decide +kernel)

private theorem row7171 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(198, false), (227, false), (256, false)] = true :=
  Origin.satisfied (.red 28 198) cube124 f hs hg (by decide +kernel)

private theorem row7360 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(167, false), (197, false), (227, false)] = true :=
  Origin.satisfied (.red 29 167) cube124 f hs hg (by decide +kernel)

private theorem row7492 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(81, false), (112, false), (143, false)] = true :=
  Origin.satisfied (.red 30 81) cube124 f hs hg (by decide +kernel)

private theorem row7605 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(194, false), (225, false), (256, false)] = true :=
  Origin.satisfied (.red 30 194) cube124 f hs hg (by decide +kernel)

private theorem row7607 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(196, false), (227, false), (258, false)] = true :=
  Origin.satisfied (.red 30 196) cube124 f hs hg (by decide +kernel)

private theorem row7838 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(211, false), (243, false), (275, false)] = true :=
  Origin.satisfied (.red 31 211) cube124 f hs hg (by decide +kernel)

private theorem row7970 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(129, false), (162, false), (195, false)] = true :=
  Origin.satisfied (.red 32 129) cube124 f hs hg (by decide +kernel)

private theorem row8024 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(183, false), (216, false), (249, false)] = true :=
  Origin.satisfied (.red 32 183) cube124 f hs hg (by decide +kernel)

private theorem row8033 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(192, false), (225, false), (258, false)] = true :=
  Origin.satisfied (.red 32 192) cube124 f hs hg (by decide +kernel)

private theorem row8201 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(148, false), (182, false), (216, false)] = true :=
  Origin.satisfied (.red 33 148) cube124 f hs hg (by decide +kernel)

private theorem row8241 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(188, false), (222, false), (256, false)] = true :=
  Origin.satisfied (.red 33 188) cube124 f hs hg (by decide +kernel)

private theorem row8415 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(152, false), (187, false), (222, false)] = true :=
  Origin.satisfied (.red 34 152) cube124 f hs hg (by decide +kernel)

private theorem row8555 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(84, false), (120, false), (156, false)] = true :=
  Origin.satisfied (.red 35 84) cube124 f hs hg (by decide +kernel)

private theorem row8978 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(97, false), (135, false), (173, false)] = true :=
  Origin.satisfied (.red 37 97) cube124 f hs hg (by decide +kernel)

private theorem row9030 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(149, false), (187, false), (225, false)] = true :=
  Origin.satisfied (.red 37 149) cube124 f hs hg (by decide +kernel)

private theorem row9063 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(182, false), (220, false), (258, false)] = true :=
  Origin.satisfied (.red 37 182) cube124 f hs hg (by decide +kernel)

private theorem row9227 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(144, false), (183, false), (222, false)] = true :=
  Origin.satisfied (.red 38 144) cube124 f hs hg (by decide +kernel)

private theorem row9425 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(142, false), (182, false), (222, false)] = true :=
  Origin.satisfied (.red 39 142) cube124 f hs hg (by decide +kernel)

private theorem row9430 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(147, false), (187, false), (227, false)] = true :=
  Origin.satisfied (.red 39 147) cube124 f hs hg (by decide +kernel)

private theorem row9596 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(115, false), (156, false), (197, false)] = true :=
  Origin.satisfied (.red 40 115) cube124 f hs hg (by decide +kernel)

private theorem row9613 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(132, false), (173, false), (214, false)] = true :=
  Origin.satisfied (.red 40 132) cube124 f hs hg (by decide +kernel)

private theorem row9624 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(143, false), (184, false), (225, false)] = true :=
  Origin.satisfied (.red 40 143) cube124 f hs hg (by decide +kernel)

private theorem row9654 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(173, false), (214, false), (255, false)] = true :=
  Origin.satisfied (.red 40 173) cube124 f hs hg (by decide +kernel)

private theorem row9818 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(141, false), (183, false), (225, false)] = true :=
  Origin.satisfied (.red 41 141) cube124 f hs hg (by decide +kernel)

private theorem row9849 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(172, false), (214, false), (256, false)] = true :=
  Origin.satisfied (.red 41 172) cube124 f hs hg (by decide +kernel)

private theorem row9851 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(174, false), (216, false), (258, false)] = true :=
  Origin.satisfied (.red 41 174) cube124 f hs hg (by decide +kernel)

private theorem row9968 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(97, false), (140, false), (183, false)] = true :=
  Origin.satisfied (.red 42 97) cube124 f hs hg (by decide +kernel)

private theorem row10001 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(130, false), (173, false), (216, false)] = true :=
  Origin.satisfied (.red 42 130) cube124 f hs hg (by decide +kernel)

private theorem row10010 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(139, false), (182, false), (225, false)] = true :=
  Origin.satisfied (.red 42 139) cube124 f hs hg (by decide +kernel)

private theorem row10162 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(99, false), (143, false), (187, false)] = true :=
  Origin.satisfied (.red 43 99) cube124 f hs hg (by decide +kernel)

private theorem row10202 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(139, false), (183, false), (227, false)] = true :=
  Origin.satisfied (.red 43 139) cube124 f hs hg (by decide +kernel)

private theorem row10233 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(170, false), (214, false), (258, false)] = true :=
  Origin.satisfied (.red 43 170) cube124 f hs hg (by decide +kernel)

private theorem row10350 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(97, false), (142, false), (187, false)] = true :=
  Origin.satisfied (.red 44 97) cube124 f hs hg (by decide +kernel)

private theorem row10592 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(151, false), (197, false), (243, false)] = true :=
  Origin.satisfied (.red 45 151) cube124 f hs hg (by decide +kernel)

private theorem row10990 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(179, false), (227, false), (275, false)] = true :=
  Origin.satisfied (.red 47 179) cube124 f hs hg (by decide +kernel)

private theorem row11117 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(124, false), (173, false), (222, false)] = true :=
  Origin.satisfied (.red 48 124) cube124 f hs hg (by decide +kernel)

private theorem row11287 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(114, false), (164, false), (214, false)] = true :=
  Origin.satisfied (.red 49 114) cube124 f hs hg (by decide +kernel)

private theorem row11316 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(143, false), (193, false), (243, false)] = true :=
  Origin.satisfied (.red 49 143) cube124 f hs hg (by decide +kernel)

private theorem row11348 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(175, false), (225, false), (275, false)] = true :=
  Origin.satisfied (.red 49 175) cube124 f hs hg (by decide +kernel)

private theorem row11463 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(112, false), (163, false), (214, false)] = true :=
  Origin.satisfied (.red 50 112) cube124 f hs hg (by decide +kernel)

private theorem row11524 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(173, false), (224, false), (275, false)] = true :=
  Origin.satisfied (.red 50 173) cube124 f hs hg (by decide +kernel)

private theorem row11648 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(121, false), (173, false), (225, false)] = true :=
  Origin.satisfied (.red 51 121) cube124 f hs hg (by decide +kernel)

private theorem row12016 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(143, false), (197, false), (251, false)] = true :=
  Origin.satisfied (.red 53 143) cube124 f hs hg (by decide +kernel)

private theorem row12342 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(131, false), (187, false), (243, false)] = true :=
  Origin.satisfied (.red 55 131) cube124 f hs hg (by decide +kernel)

private theorem row12639 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(98, false), (156, false), (214, false)] = true :=
  Origin.satisfied (.red 57 98) cube124 f hs hg (by decide +kernel)

private theorem row12841 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(138, false), (197, false), (256, false)] = true :=
  Origin.satisfied (.red 58 138) cube124 f hs hg (by decide +kernel)

private theorem row12860 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(157, false), (216, false), (275, false)] = true :=
  Origin.satisfied (.red 58 157) cube124 f hs hg (by decide +kernel)

private theorem row13142 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(121, false), (182, false), (243, false)] = true :=
  Origin.satisfied (.red 60 121) cube124 f hs hg (by decide +kernel)

private theorem row13147 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(126, false), (187, false), (248, false)] = true :=
  Origin.satisfied (.red 60 126) cube124 f hs hg (by decide +kernel)

private theorem row13157 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(136, false), (197, false), (258, false)] = true :=
  Origin.satisfied (.red 60 136) cube124 f hs hg (by decide +kernel)

private theorem row13174 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(153, false), (214, false), (275, false)] = true :=
  Origin.satisfied (.red 60 153) cube124 f hs hg (by decide +kernel)

private theorem row13580 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(97, false), (161, false), (225, false)] = true :=
  Origin.satisfied (.red 63 97) cube124 f hs hg (by decide +kernel)

private theorem row13730 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(97, false), (162, false), (227, false)] = true :=
  Origin.satisfied (.red 64 97) cube124 f hs hg (by decide +kernel)

private theorem row14327 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(114, false), (183, false), (252, false)] = true :=
  Origin.satisfied (.red 68 114) cube124 f hs hg (by decide +kernel)

private theorem row14331 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(118, false), (187, false), (256, false)] = true :=
  Origin.satisfied (.red 68 118) cube124 f hs hg (by decide +kernel)

private theorem row14456 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(103, false), (173, false), (243, false)] = true :=
  Origin.satisfied (.red 69 103) cube124 f hs hg (by decide +kernel)

private theorem row14563 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(72, false), (143, false), (214, false)] = true :=
  Origin.satisfied (.red 70 72) cube124 f hs hg (by decide +kernel)

private theorem row14666 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(39, false), (111, false), (183, false)] = true :=
  Origin.satisfied (.red 71 39) cube124 f hs hg (by decide +kernel)

private theorem row14871 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(110, false), (183, false), (256, false)] = true :=
  Origin.satisfied (.red 72 110) cube124 f hs hg (by decide +kernel)

private theorem row15001 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(108, false), (182, false), (256, false)] = true :=
  Origin.satisfied (.red 73 108) cube124 f hs hg (by decide +kernel)

private theorem row15131 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(108, false), (183, false), (258, false)] = true :=
  Origin.satisfied (.red 74 108) cube124 f hs hg (by decide +kernel)

private theorem row15520 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(119, false), (197, false), (275, false)] = true :=
  Origin.satisfied (.red 77 119) cube124 f hs hg (by decide +kernel)

private theorem row15940 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(63, false), (145, false), (227, false)] = true :=
  Origin.satisfied (.red 81 63) cube124 f hs hg (by decide +kernel)

private theorem row16081 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(90, false), (173, false), (256, false)] = true :=
  Origin.satisfied (.red 82 90) cube124 f hs hg (by decide +kernel)

private theorem row16301 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(88, false), (173, false), (258, false)] = true :=
  Origin.satisfied (.red 84 88) cube124 f hs hg (by decide +kernel)

private theorem row16496 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(69, false), (156, false), (243, false)] = true :=
  Origin.satisfied (.red 86 69) cube124 f hs hg (by decide +kernel)

private theorem row16630 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(99, false), (187, false), (275, false)] = true :=
  Origin.satisfied (.red 87 99) cube124 f hs hg (by decide +kernel)

private theorem row17315 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(24, false), (120, false), (216, false)] = true :=
  Origin.satisfied (.red 95 24) cube124 f hs hg (by decide +kernel)

private theorem row17831 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(54, false), (156, false), (258, false)] = true :=
  Origin.satisfied (.red 101 54) cube124 f hs hg (by decide +kernel)

private theorem row19339 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(156, true), (157, true), (158, true), (159, true), (160, true), (161, true), (162, true), (163, true), (164, true), (165, true), (166, true), (167, true), (168, true), (169, true), (170, true), (171, true), (172, true)] = true :=
  Origin.satisfied (.blue 0 156) cube124 f hs hg (by decide +kernel)

private theorem row19595 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(150, true), (152, true), (154, true), (156, true), (158, true), (160, true), (162, true), (164, true), (166, true), (168, true), (170, true), (172, true), (174, true), (176, true), (178, true), (180, true), (182, true)] = true :=
  Origin.satisfied (.blue 1 150) cube124 f hs hg (by decide +kernel)

private theorem row19611 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(166, true), (168, true), (170, true), (172, true), (174, true), (176, true), (178, true), (180, true), (182, true), (184, true), (186, true), (188, true), (190, true), (192, true), (194, true), (196, true), (198, true)] = true :=
  Origin.satisfied (.blue 1 166) cube124 f hs hg (by decide +kernel)

private theorem row19821 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(130, true), (133, true), (136, true), (139, true), (142, true), (145, true), (148, true), (151, true), (154, true), (157, true), (160, true), (163, true), (166, true), (169, true), (172, true), (175, true), (178, true)] = true :=
  Origin.satisfied (.blue 2 130) cube124 f hs hg (by decide +kernel)

private theorem row19823 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(132, true), (135, true), (138, true), (141, true), (144, true), (147, true), (150, true), (153, true), (156, true), (159, true), (162, true), (165, true), (168, true), (171, true), (174, true), (177, true), (180, true)] = true :=
  Origin.satisfied (.blue 2 132) cube124 f hs hg (by decide +kernel)

private theorem row19827 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(136, true), (139, true), (142, true), (145, true), (148, true), (151, true), (154, true), (157, true), (160, true), (163, true), (166, true), (169, true), (172, true), (175, true), (178, true), (181, true), (184, true)] = true :=
  Origin.satisfied (.blue 2 136) cube124 f hs hg (by decide +kernel)

private theorem row19856 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(165, true), (168, true), (171, true), (174, true), (177, true), (180, true), (183, true), (186, true), (189, true), (192, true), (195, true), (198, true), (201, true), (204, true), (207, true), (210, true), (213, true)] = true :=
  Origin.satisfied (.blue 2 165) cube124 f hs hg (by decide +kernel)

private theorem row20254 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(119, true), (124, true), (129, true), (134, true), (139, true), (144, true), (149, true), (154, true), (159, true), (164, true), (169, true), (174, true), (179, true), (184, true), (189, true), (194, true), (199, true)] = true :=
  Origin.satisfied (.blue 4 119) cube124 f hs hg (by decide +kernel)

private theorem row20623 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(108, true), (115, true), (122, true), (129, true), (136, true), (143, true), (150, true), (157, true), (164, true), (171, true), (178, true), (185, true), (192, true), (199, true), (206, true), (213, true), (220, true)] = true :=
  Origin.satisfied (.blue 6 108) cube124 f hs hg (by decide +kernel)

private theorem row20655 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(140, true), (147, true), (154, true), (161, true), (168, true), (175, true), (182, true), (189, true), (196, true), (203, true), (210, true), (217, true), (224, true), (231, true), (238, true), (245, true), (252, true)] = true :=
  Origin.satisfied (.blue 6 140) cube124 f hs hg (by decide +kernel)

private theorem row20824 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(143, true), (151, true), (159, true), (167, true), (175, true), (183, true), (191, true), (199, true), (207, true), (215, true), (223, true), (231, true), (239, true), (247, true), (255, true), (263, true), (271, true)] = true :=
  Origin.satisfied (.blue 7 143) cube124 f hs hg (by decide +kernel)

private theorem row20894 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(63, true), (72, true), (81, true), (90, true), (99, true), (108, true), (117, true), (126, true), (135, true), (144, true), (153, true), (162, true), (171, true), (180, true), (189, true), (198, true), (207, true)] = true :=
  Origin.satisfied (.blue 8 63) cube124 f hs hg (by decide +kernel)

private theorem row20934 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(103, true), (112, true), (121, true), (130, true), (139, true), (148, true), (157, true), (166, true), (175, true), (184, true), (193, true), (202, true), (211, true), (220, true), (229, true), (238, true), (247, true)] = true :=
  Origin.satisfied (.blue 8 103) cube124 f hs hg (by decide +kernel)

private theorem row20960 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(129, true), (138, true), (147, true), (156, true), (165, true), (174, true), (183, true), (192, true), (201, true), (210, true), (219, true), (228, true), (237, true), (246, true), (255, true), (264, true), (273, true)] = true :=
  Origin.satisfied (.blue 8 129) cube124 f hs hg (by decide +kernel)

private theorem row21053 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(88, true), (98, true), (108, true), (118, true), (128, true), (138, true), (148, true), (158, true), (168, true), (178, true), (188, true), (198, true), (208, true), (218, true), (228, true), (238, true), (248, true)] = true :=
  Origin.satisfied (.blue 9 88) cube124 f hs hg (by decide +kernel)

private theorem row21075 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(110, true), (120, true), (130, true), (140, true), (150, true), (160, true), (170, true), (180, true), (190, true), (200, true), (210, true), (220, true), (230, true), (240, true), (250, true), (260, true), (270, true)] = true :=
  Origin.satisfied (.blue 9 110) cube124 f hs hg (by decide +kernel)

private theorem row21076 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(111, true), (121, true), (131, true), (141, true), (151, true), (161, true), (171, true), (181, true), (191, true), (201, true), (211, true), (221, true), (231, true), (241, true), (251, true), (261, true), (271, true)] = true :=
  Origin.satisfied (.blue 9 111) cube124 f hs hg (by decide +kernel)

private theorem row21169 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(86, true), (97, true), (108, true), (119, true), (130, true), (141, true), (152, true), (163, true), (174, true), (185, true), (196, true), (207, true), (218, true), (229, true), (240, true), (251, true), (262, true)] = true :=
  Origin.satisfied (.blue 10 86) cube124 f hs hg (by decide +kernel)

private theorem row21180 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(97, true), (108, true), (119, true), (130, true), (141, true), (152, true), (163, true), (174, true), (185, true), (196, true), (207, true), (218, true), (229, true), (240, true), (251, true), (262, true), (273, true)] = true :=
  Origin.satisfied (.blue 10 97) cube124 f hs hg (by decide +kernel)

private theorem row21419 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(24, true), (39, true), (54, true), (69, true), (84, true), (99, true), (114, true), (129, true), (144, true), (159, true), (174, true), (189, true), (204, true), (219, true), (234, true), (249, true), (264, true)] = true :=
  Origin.satisfied (.blue 14 24) cube124 f hs hg (by decide +kernel)

private theorem row21480 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(238, false), (258, false)] = true :=
  Origin.satisfied (.pair 19) cube124 f hs hg (by decide +kernel)

private theorem row21482 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(234, false), (256, false)] = true :=
  Origin.satisfied (.pair 21) cube124 f hs hg (by decide +kernel)

private theorem row21492 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(214, false), (246, false)] = true :=
  Origin.satisfied (.pair 31) cube124 f hs hg (by decide +kernel)

private theorem row21495 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(208, false), (243, false)] = true :=
  Origin.satisfied (.pair 34) cube124 f hs hg (by decide +kernel)

private theorem row21511 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(176, false), (227, false)] = true :=
  Origin.satisfied (.pair 50) cube124 f hs hg (by decide +kernel)

private theorem row21522 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(154, false), (216, false)] = true :=
  Origin.satisfied (.pair 61) cube124 f hs hg (by decide +kernel)

private theorem row21524 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(150, false), (214, false)] = true :=
  Origin.satisfied (.pair 63) cube124 f hs hg (by decide +kernel)

private theorem row21556 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(86, false), (182, false)] = true :=
  Origin.satisfied (.pair 95) cube124 f hs hg (by decide +kernel)

private theorem row21603 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(261, false)] = true :=
  Origin.satisfied (.guard (261, false)) cube124 f hs hg (by decide +kernel)

private theorem row21604 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(262, false)] = true :=
  Origin.satisfied (.guard (262, false)) cube124 f hs hg (by decide +kernel)

private theorem row21605 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(263, false)] = true :=
  Origin.satisfied (.guard (263, false)) cube124 f hs hg (by decide +kernel)

private theorem row21606 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(264, false)] = true :=
  Origin.satisfied (.guard (264, false)) cube124 f hs hg (by decide +kernel)

private theorem row21612 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(270, false)] = true :=
  Origin.satisfied (.guard (270, false)) cube124 f hs hg (by decide +kernel)

private theorem row21613 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(271, false)] = true :=
  Origin.satisfied (.guard (271, false)) cube124 f hs hg (by decide +kernel)

private theorem row21615 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(273, false)] = true :=
  Origin.satisfied (.guard (273, false)) cube124 f hs hg (by decide +kernel)

private theorem row21617 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(275, true)] = true :=
  Origin.satisfied (.guard (275, true)) cube124 f hs hg (by decide +kernel)

private theorem row21618 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(258, true)] = true :=
  Origin.satisfied (.guard (258, true)) cube124 f hs hg (by decide +kernel)

private theorem row21619 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(245, false)] = true :=
  Origin.satisfied (.guard (245, false)) cube124 f hs hg (by decide +kernel)

private theorem row21620 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(243, true)] = true :=
  Origin.satisfied (.guard (243, true)) cube124 f hs hg (by decide +kernel)

private theorem row21621 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(229, false)] = true :=
  Origin.satisfied (.guard (229, false)) cube124 f hs hg (by decide +kernel)

private theorem row21625 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(247, false)] = true :=
  Origin.satisfied (.guard (247, false)) cube124 f hs hg (by decide +kernel)

private theorem row21626 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(250, false)] = true :=
  Origin.satisfied (.guard (250, false)) cube124 f hs hg (by decide +kernel)

private theorem row21627 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(256, true)] = true :=
  Origin.satisfied (.guard (256, true)) cube124 f hs hg (by decide +kernel)

private theorem row21629 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(202, false)] = true :=
  Origin.satisfied (.guard (202, false)) cube124 f hs hg (by decide +kernel)

private theorem row21630 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(217, false)] = true :=
  Origin.satisfied (.guard (217, false)) cube124 f hs hg (by decide +kernel)

private theorem row21631 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(214, true)] = true :=
  Origin.satisfied (.guard (214, true)) cube124 f hs hg (by decide +kernel)

private theorem row21632 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(221, false)] = true :=
  Origin.satisfied (.guard (221, false)) cube124 f hs hg (by decide +kernel)

private theorem row21633 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(213, false)] = true :=
  Origin.satisfied (.guard (213, false)) cube124 f hs hg (by decide +kernel)

private theorem row21634 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(225, true)] = true :=
  Origin.satisfied (.guard (225, true)) cube124 f hs hg (by decide +kernel)

private theorem row21635 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(197, true)] = true :=
  Origin.satisfied (.guard (197, true)) cube124 f hs hg (by decide +kernel)

private theorem row21636 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(181, false)] = true :=
  Origin.satisfied (.guard (181, false)) cube124 f hs hg (by decide +kernel)

private theorem row21637 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(187, true)] = true :=
  Origin.satisfied (.guard (187, true)) cube124 f hs hg (by decide +kernel)

private theorem row21639 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(227, true)] = true :=
  Origin.satisfied (.guard (227, true)) cube124 f hs hg (by decide +kernel)

private theorem row21640 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(171, false)] = true :=
  Origin.satisfied (.guard (171, false)) cube124 f hs hg (by decide +kernel)

private theorem row21641 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(186, false)] = true :=
  Origin.satisfied (.guard (186, false)) cube124 f hs hg (by decide +kernel)

private theorem row21642 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(191, false)] = true :=
  Origin.satisfied (.guard (191, false)) cube124 f hs hg (by decide +kernel)

private theorem row21643 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(216, true)] = true :=
  Origin.satisfied (.guard (216, true)) cube124 f hs hg (by decide +kernel)

private theorem row21644 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(168, false)] = true :=
  Origin.satisfied (.guard (168, false)) cube124 f hs hg (by decide +kernel)

private theorem row21645 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(165, false)] = true :=
  Origin.satisfied (.guard (165, false)) cube124 f hs hg (by decide +kernel)

private theorem row21646 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(166, false)] = true :=
  Origin.satisfied (.guard (166, false)) cube124 f hs hg (by decide +kernel)

private theorem row21647 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(173, true)] = true :=
  Origin.satisfied (.guard (173, true)) cube124 f hs hg (by decide +kernel)

private theorem row21648 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) : CNF.Clause.eval f [(222, true)] = true :=
  Origin.satisfied (.guard (222, true)) cube124 f hs hg (by decide +kernel)

private theorem node0 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) (b0 : f 143 = true) (b1 : f 182 = true) : False := by
  have h0 : f 173 = true := by simpa [CNF.Clause.eval] using (row21647 f hs hg)
  have h1 : f 258 = true := by simpa [CNF.Clause.eval] using (row21618 f hs hg)
  have h2 : f 88 = false := by simpa [CNF.Clause.eval, h0, h1] using (row16301 f hs hg)
  have h3 : f 216 = true := by simpa [CNF.Clause.eval] using (row21643 f hs hg)
  have h4 : f 275 = true := by simpa [CNF.Clause.eval] using (row21617 f hs hg)
  have h5 : f 157 = false := by simpa [CNF.Clause.eval, h3, h4] using (row12860 f hs hg)
  have h6 : f 187 = true := by simpa [CNF.Clause.eval] using (row21637 f hs hg)
  have h7 : f 158 = false := by simpa [CNF.Clause.eval, h6, h3] using (row7131 f hs hg)
  have h8 : f 159 = false := by simpa [CNF.Clause.eval, h0, h6] using (row3592 f hs hg)
  have h9 : f 214 = true := by simpa [CNF.Clause.eval] using (row21631 f hs hg)
  have h10 : f 160 = false := by simpa [CNF.Clause.eval, h6, h9] using (row6687 f hs hg)
  have h11 : f 86 = false := by simpa [CNF.Clause.eval, b1] using (row21556 f hs hg)
  have h12 : f 256 = true := by simpa [CNF.Clause.eval] using (row21627 f hs hg)
  have h13 : f 108 = false := by simpa [CNF.Clause.eval, b1, h12] using (row15001 f hs hg)
  have h14 : f 197 = true := by simpa [CNF.Clause.eval] using (row21635 f hs hg)
  have h15 : f 119 = false := by simpa [CNF.Clause.eval, h14, h4] using (row15520 f hs hg)
  have h16 : f 130 = false := by simpa [CNF.Clause.eval, h0, h3] using (row10001 f hs hg)
  have h17 : f 136 = false := by simpa [CNF.Clause.eval, h14, h1] using (row13157 f hs hg)
  have h18 : f 225 = true := by simpa [CNF.Clause.eval] using (row21634 f hs hg)
  have h19 : f 139 = false := by simpa [CNF.Clause.eval, b1, h18] using (row10010 f hs hg)
  have h20 : f 222 = true := by simpa [CNF.Clause.eval] using (row21648 f hs hg)
  have h21 : f 142 = false := by simpa [CNF.Clause.eval, b1, h20] using (row9425 f hs hg)
  have h22 : f 148 = false := by simpa [CNF.Clause.eval, b1, h3] using (row8201 f hs hg)
  have h23 : f 243 = true := by simpa [CNF.Clause.eval] using (row21620 f hs hg)
  have h24 : f 151 = false := by simpa [CNF.Clause.eval, h14, h23] using (row10592 f hs hg)
  have h25 : f 154 = false := by simpa [CNF.Clause.eval, h3] using (row21522 f hs hg)
  have h26 : f 103 = false := by simpa [CNF.Clause.eval, h0, h23] using (row14456 f hs hg)
  have h27 : f 121 = false := by simpa [CNF.Clause.eval, b1, h23] using (row13142 f hs hg)
  have h28 : f 166 = false := by simpa [CNF.Clause.eval] using (row21646 f hs hg)
  have h29 : f 175 = false := by simpa [CNF.Clause.eval, h18, h4] using (row11348 f hs hg)
  have h30 : f 184 = false := by simpa [CNF.Clause.eval, b0, h18] using (row9624 f hs hg)
  have h31 : f 193 = false := by simpa [CNF.Clause.eval, b0, h23] using (row11316 f hs hg)
  have h32 : f 202 = false := by simpa [CNF.Clause.eval] using (row21629 f hs hg)
  have h33 : f 211 = false := by simpa [CNF.Clause.eval, h23, h4] using (row7838 f hs hg)
  have h34 : f 220 = false := by simpa [CNF.Clause.eval, b1, h1] using (row9063 f hs hg)
  have h35 : f 229 = false := by simpa [CNF.Clause.eval] using (row21621 f hs hg)
  have h36 : f 238 = false := by simpa [CNF.Clause.eval, h1] using (row21480 f hs hg)
  have h37 : f 247 = false := by simpa [CNF.Clause.eval] using (row21625 f hs hg)
  have h38 : f 112 = true := by simpa [CNF.Clause.eval, h26, h27, h16, h19, h22, h5, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37] using (row20934 f hs hg)
  have h39 : f 163 = false := by simpa [CNF.Clause.eval, h38, h9] using (row11463 f hs hg)
  have h40 : f 169 = false := by simpa [CNF.Clause.eval, h14, h18] using (row6920 f hs hg)
  have h41 : f 172 = false := by simpa [CNF.Clause.eval, h9, h12] using (row9849 f hs hg)
  have h42 : f 178 = false := by simpa [CNF.Clause.eval, h14, h3] using (row4841 f hs hg)
  have h43 : f 181 = false := by simpa [CNF.Clause.eval] using (row21636 f hs hg)
  have h44 : f 145 = true := by simpa [CNF.Clause.eval, h17, h19, h21, h22, h24, h25, h5, h10, h39, h28, h40, h41, h29, h42, h43, h30] using (row19827 f hs hg)
  have h45 : f 141 = false := by simpa [CNF.Clause.eval, b0, h44] using (row418 f hs hg)
  have h46 : f 152 = false := by simpa [CNF.Clause.eval, h6, h20] using (row8415 f hs hg)
  have h47 : f 174 = false := by simpa [CNF.Clause.eval, h3, h1] using (row9851 f hs hg)
  have h48 : f 185 = false := by simpa [CNF.Clause.eval, h9, h23] using (row7158 f hs hg)
  have h49 : f 227 = true := by simpa [CNF.Clause.eval] using (row21639 f hs hg)
  have h50 : f 196 = false := by simpa [CNF.Clause.eval, h49, h1] using (row7607 f hs hg)
  have h51 : f 207 = false := by simpa [CNF.Clause.eval, h18, h23] using (row4628 f hs hg)
  have h52 : f 218 = false := by simpa [CNF.Clause.eval, h9, h3] using (row491 f hs hg)
  have h53 : f 240 = false := by simpa [CNF.Clause.eval, h9, h49] using (row3395 f hs hg)
  have h54 : f 251 = false := by simpa [CNF.Clause.eval, b0, h14] using (row12016 f hs hg)
  have h55 : f 262 = false := by simpa [CNF.Clause.eval] using (row21604 f hs hg)
  have h56 : f 97 = true := by simpa [CNF.Clause.eval, h11, h13, h15, h16, h45, h46, h39, h47, h48, h50, h51, h52, h35, h53, h54, h55] using (row21169 f hs hg)
  have h57 : f 161 = false := by simpa [CNF.Clause.eval, h56, h18] using (row13580 f hs hg)
  have h58 : f 162 = false := by simpa [CNF.Clause.eval, h56, h49] using (row13730 f hs hg)
  have h59 : f 164 = false := by simpa [CNF.Clause.eval, h0, b1] using (row2317 f hs hg)
  have h60 : f 165 = false := by simpa [CNF.Clause.eval] using (row21645 f hs hg)
  have h61 : f 167 = false := by simpa [CNF.Clause.eval, b1, h14] using (row3850 f hs hg)
  have h62 : f 168 = false := by simpa [CNF.Clause.eval] using (row21644 f hs hg)
  have h63 : f 170 = false := by simpa [CNF.Clause.eval, h9, h1] using (row10233 f hs hg)
  have h64 : f 171 = false := by simpa [CNF.Clause.eval] using (row21640 f hs hg)
  have h65 : f 156 = true := by simpa [CNF.Clause.eval, h5, h7, h8, h10, h57, h58, h39, h59, h60, h28, h61, h62, h40, h63, h64, h41] using (row19339 f hs hg)
  have h66 : f 98 = false := by simpa [CNF.Clause.eval, h65, h9] using (row12639 f hs hg)
  have h67 : f 118 = false := by simpa [CNF.Clause.eval, h6, h12] using (row14331 f hs hg)
  have h68 : f 131 = false := by simpa [CNF.Clause.eval, h6, h23] using (row12342 f hs hg)
  have h69 : f 191 = false := by simpa [CNF.Clause.eval] using (row21642 f hs hg)
  have h70 : f 201 = false := by simpa [CNF.Clause.eval, h9, h49] using (row3382 f hs hg)
  have h71 : f 221 = false := by simpa [CNF.Clause.eval] using (row21632 f hs hg)
  have h72 : f 231 = false := by simpa [CNF.Clause.eval, h14, h9] using (row4374 f hs hg)
  have h73 : f 241 = false := by simpa [CNF.Clause.eval, h1, h4] using (row4418 f hs hg)
  have h74 : f 261 = false := by simpa [CNF.Clause.eval] using (row21603 f hs hg)
  have h75 : f 271 = false := by simpa [CNF.Clause.eval] using (row21613 f hs hg)
  have h76 : f 111 = true := by simpa [CNF.Clause.eval, h27, h68, h45, h24, h57, h64, h43, h69, h70, h33, h71, h72, h73, h54, h74, h75] using (row21076 f hs hg)
  have h77 : f 128 = false := by simpa [CNF.Clause.eval, h76, h44] using (row4288 f hs hg)
  have h78 : f 138 = false := by simpa [CNF.Clause.eval, h14, h12] using (row12841 f hs hg)
  have h79 : f 188 = false := by simpa [CNF.Clause.eval, h20, h12] using (row8241 f hs hg)
  have h80 : f 198 = false := by simpa [CNF.Clause.eval, b1, h9] using (row4113 f hs hg)
  have h81 : f 208 = false := by simpa [CNF.Clause.eval, h23] using (row21495 f hs hg)
  have h82 : f 228 = false := by simpa [CNF.Clause.eval, h23, h1] using (row3911 f hs hg)
  have h83 : f 63 = false := by simpa [CNF.Clause.eval, h44, h49] using (row15940 f hs hg)
  have h84 : f 72 = false := by simpa [CNF.Clause.eval, b0, h9] using (row14563 f hs hg)
  have h85 : f 81 = false := by simpa [CNF.Clause.eval, h38, b0] using (row7492 f hs hg)
  have h86 : f 90 = false := by simpa [CNF.Clause.eval, h0, h12] using (row16081 f hs hg)
  have h87 : f 99 = false := by simpa [CNF.Clause.eval, b0, h6] using (row10162 f hs hg)
  have h88 : f 117 = false := by simpa [CNF.Clause.eval, h44, h0] using (row6868 f hs hg)
  have h89 : f 135 = false := by simpa [CNF.Clause.eval, h56, h0] using (row8978 f hs hg)
  have h90 : f 144 = false := by simpa [CNF.Clause.eval, b0, h44] using (row144 f hs hg)
  have h91 : f 153 = false := by simpa [CNF.Clause.eval, h9, h4] using (row13174 f hs hg)
  have h92 : f 180 = false := by simpa [CNF.Clause.eval, h14, h9] using (row4357 f hs hg)
  have h93 : f 189 = false := by simpa [CNF.Clause.eval, h3, h23] using (row6716 f hs hg)
  have h94 : f 126 = true := by simpa [CNF.Clause.eval, h83, h84, h85, h86, h87, h13, h88, h89, h90, h91, h58, h64, h92, h93, h80, h51] using (row20894 f hs hg)
  have h95 : f 248 = false := by simpa [CNF.Clause.eval, h94, h6] using (row13147 f hs hg)
  simpa [CNF.Clause.eval, h2, h66, h13, h67, h77, h78, h22, h7, h62, h42, h79, h80, h81, h52, h82, h36, h95] using (row21053 f hs hg)

private theorem node1 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) (b0 : f 143 = true) (b1 : f 182 = false) : False := by
  have h0 : f 197 = true := by simpa [CNF.Clause.eval] using (row21635 f hs hg)
  have h1 : f 256 = true := by simpa [CNF.Clause.eval] using (row21627 f hs hg)
  have h2 : f 138 = false := by simpa [CNF.Clause.eval, h0, h1] using (row12841 f hs hg)
  have h3 : f 187 = true := by simpa [CNF.Clause.eval] using (row21637 f hs hg)
  have h4 : f 227 = true := by simpa [CNF.Clause.eval] using (row21639 f hs hg)
  have h5 : f 147 = false := by simpa [CNF.Clause.eval, h3, h4] using (row9430 f hs hg)
  have h6 : f 173 = true := by simpa [CNF.Clause.eval] using (row21647 f hs hg)
  have h7 : f 166 = false := by simpa [CNF.Clause.eval] using (row21646 f hs hg)
  have h8 : f 168 = false := by simpa [CNF.Clause.eval] using (row21644 f hs hg)
  have h9 : f 214 = true := by simpa [CNF.Clause.eval] using (row21631 f hs hg)
  have h10 : f 258 = true := by simpa [CNF.Clause.eval] using (row21618 f hs hg)
  have h11 : f 170 = false := by simpa [CNF.Clause.eval, h9, h10] using (row10233 f hs hg)
  have h12 : f 172 = false := by simpa [CNF.Clause.eval, h9, h1] using (row9849 f hs hg)
  have h13 : f 216 = true := by simpa [CNF.Clause.eval] using (row21643 f hs hg)
  have h14 : f 174 = false := by simpa [CNF.Clause.eval, h13, h10] using (row9851 f hs hg)
  have h15 : f 176 = false := by simpa [CNF.Clause.eval, h4] using (row21511 f hs hg)
  have h16 : f 178 = false := by simpa [CNF.Clause.eval, h0, h13] using (row4841 f hs hg)
  have h17 : f 180 = false := by simpa [CNF.Clause.eval, h0, h9] using (row4357 f hs hg)
  have h18 : f 225 = true := by simpa [CNF.Clause.eval] using (row21634 f hs hg)
  have h19 : f 184 = false := by simpa [CNF.Clause.eval, b0, h18] using (row9624 f hs hg)
  have h20 : f 186 = false := by simpa [CNF.Clause.eval] using (row21641 f hs hg)
  have h21 : f 222 = true := by simpa [CNF.Clause.eval] using (row21648 f hs hg)
  have h22 : f 188 = false := by simpa [CNF.Clause.eval, h21, h1] using (row8241 f hs hg)
  have h23 : f 192 = false := by simpa [CNF.Clause.eval, h18, h10] using (row8033 f hs hg)
  have h24 : f 194 = false := by simpa [CNF.Clause.eval, h18, h1] using (row7605 f hs hg)
  have h25 : f 196 = false := by simpa [CNF.Clause.eval, h4, h10] using (row7607 f hs hg)
  have h26 : f 198 = false := by simpa [CNF.Clause.eval, h4, h1] using (row7171 f hs hg)
  have h27 : f 190 = true := by simpa [CNF.Clause.eval, h7, h8, h11, h12, h14, h15, h16, h17, b1, h19, h20, h22, h23, h24, h25, h26] using (row19611 f hs hg)
  have h28 : f 156 = false := by simpa [CNF.Clause.eval, h6, h27] using (row4333 f hs hg)
  have h29 : f 165 = false := by simpa [CNF.Clause.eval] using (row21645 f hs hg)
  have h30 : f 183 = false := by simpa [CNF.Clause.eval, h27, h0] using (row1810 f hs hg)
  have h31 : f 201 = false := by simpa [CNF.Clause.eval, h9, h4] using (row3382 f hs hg)
  have h32 : f 210 = false := by simpa [CNF.Clause.eval, h13, h21] using (row1571 f hs hg)
  have h33 : f 219 = false := by simpa [CNF.Clause.eval, h21, h18] using (row770 f hs hg)
  have h34 : f 243 = true := by simpa [CNF.Clause.eval] using (row21620 f hs hg)
  have h35 : f 228 = false := by simpa [CNF.Clause.eval, h34, h10] using (row3911 f hs hg)
  have h36 : f 275 = true := by simpa [CNF.Clause.eval] using (row21617 f hs hg)
  have h37 : f 237 = false := by simpa [CNF.Clause.eval, h1, h36] using (row4900 f hs hg)
  have h38 : f 246 = false := by simpa [CNF.Clause.eval, h9] using (row21492 f hs hg)
  have h39 : f 255 = false := by simpa [CNF.Clause.eval, h6, h9] using (row9654 f hs hg)
  have h40 : f 264 = false := by simpa [CNF.Clause.eval] using (row21606 f hs hg)
  have h41 : f 273 = false := by simpa [CNF.Clause.eval] using (row21615 f hs hg)
  have h42 : f 129 = true := by simpa [CNF.Clause.eval, h2, h5, h28, h29, h14, h30, h23, h31, h32, h33, h35, h37, h38, h39, h40, h41] using (row20960 f hs hg)
  have h43 : f 150 = false := by simpa [CNF.Clause.eval, h9] using (row21524 f hs hg)
  have h44 : f 152 = false := by simpa [CNF.Clause.eval, h3, h21] using (row8415 f hs hg)
  have h45 : f 154 = false := by simpa [CNF.Clause.eval, h13] using (row21522 f hs hg)
  have h46 : f 158 = false := by simpa [CNF.Clause.eval, h3, h13] using (row7131 f hs hg)
  have h47 : f 160 = false := by simpa [CNF.Clause.eval, h3, h9] using (row6687 f hs hg)
  have h48 : f 164 = false := by simpa [CNF.Clause.eval, h27, h13] using (row6465 f hs hg)
  have h49 : f 162 = true := by simpa [CNF.Clause.eval, h43, h44, h45, h28, h46, h47, h48, h7, h8, h11, h12, h14, h15, h16, h17, b1] using (row19595 f hs hg)
  have h50 : f 171 = false := by simpa [CNF.Clause.eval] using (row21640 f hs hg)
  have h51 : f 177 = false := by simpa [CNF.Clause.eval, h3, h0] using (row2590 f hs hg)
  have h52 : f 189 = false := by simpa [CNF.Clause.eval, h13, h34] using (row6716 f hs hg)
  have h53 : f 204 = false := by simpa [CNF.Clause.eval, h27, h0] using (row1817 f hs hg)
  have h54 : f 207 = false := by simpa [CNF.Clause.eval, h18, h34] using (row4628 f hs hg)
  have h55 : f 213 = false := by simpa [CNF.Clause.eval] using (row21633 f hs hg)
  have h56 : f 195 = true := by simpa [CNF.Clause.eval, h29, h8, h50, h14, h51, h17, h30, h20, h52, h23, h26, h31, h53, h54, h32, h55] using (row19856 f hs hg)
  simpa [CNF.Clause.eval, h42, h49, h56] using (row7970 f hs hg)

private theorem node2 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) (b0 : f 143 = true) : False := by
  cases h : f 182 with
  | false => exact node1 f hs hg b0 h
  | true => exact node0 f hs hg b0 h

private theorem node3 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124) (b0 : f 143 = false) : False := by
  have h0 : f 197 = true := by simpa [CNF.Clause.eval] using (row21635 f hs hg)
  have h1 : f 275 = true := by simpa [CNF.Clause.eval] using (row21617 f hs hg)
  have h2 : f 119 = false := by simpa [CNF.Clause.eval, h0, h1] using (row15520 f hs hg)
  have h3 : f 173 = true := by simpa [CNF.Clause.eval] using (row21647 f hs hg)
  have h4 : f 222 = true := by simpa [CNF.Clause.eval] using (row21648 f hs hg)
  have h5 : f 124 = false := by simpa [CNF.Clause.eval, h3, h4] using (row11117 f hs hg)
  have h6 : f 214 = true := by simpa [CNF.Clause.eval] using (row21631 f hs hg)
  have h7 : f 132 = false := by simpa [CNF.Clause.eval, h3, h6] using (row9613 f hs hg)
  have h8 : f 243 = true := by simpa [CNF.Clause.eval] using (row21620 f hs hg)
  have h9 : f 151 = false := by simpa [CNF.Clause.eval, h0, h8] using (row10592 f hs hg)
  have h10 : f 187 = true := by simpa [CNF.Clause.eval] using (row21637 f hs hg)
  have h11 : f 159 = false := by simpa [CNF.Clause.eval, h3, h10] using (row3592 f hs hg)
  have h12 : f 227 = true := by simpa [CNF.Clause.eval] using (row21639 f hs hg)
  have h13 : f 167 = false := by simpa [CNF.Clause.eval, h0, h12] using (row7360 f hs hg)
  have h14 : f 225 = true := by simpa [CNF.Clause.eval] using (row21634 f hs hg)
  have h15 : f 175 = false := by simpa [CNF.Clause.eval, h14, h1] using (row11348 f hs hg)
  have h16 : f 191 = false := by simpa [CNF.Clause.eval] using (row21642 f hs hg)
  have h17 : f 199 = false := by simpa [CNF.Clause.eval, h3, h14] using (row6474 f hs hg)
  have h18 : f 207 = false := by simpa [CNF.Clause.eval, h14, h8] using (row4628 f hs hg)
  have h19 : f 215 = false := by simpa [CNF.Clause.eval, h10, h8] using (row6938 f hs hg)
  have h20 : f 223 = false := by simpa [CNF.Clause.eval, h14, h12] using (row500 f hs hg)
  have h21 : f 231 = false := by simpa [CNF.Clause.eval, h0, h6] using (row4374 f hs hg)
  have h22 : f 256 = true := by simpa [CNF.Clause.eval] using (row21627 f hs hg)
  have h23 : f 239 = false := by simpa [CNF.Clause.eval, h4, h22] using (row4399 f hs hg)
  have h24 : f 247 = false := by simpa [CNF.Clause.eval] using (row21625 f hs hg)
  have h25 : f 255 = false := by simpa [CNF.Clause.eval, h3, h6] using (row9654 f hs hg)
  have h26 : f 263 = false := by simpa [CNF.Clause.eval] using (row21605 f hs hg)
  have h27 : f 271 = false := by simpa [CNF.Clause.eval] using (row21613 f hs hg)
  have h28 : f 183 = true := by simpa [CNF.Clause.eval, b0, h9, h11, h13, h15, h16, h17, h18, h19, h20, h21, h23, h24, h25, h26, h27] using (row20824 f hs hg)
  have h29 : f 258 = true := by simpa [CNF.Clause.eval] using (row21618 f hs hg)
  have h30 : f 108 = false := by simpa [CNF.Clause.eval, h28, h29] using (row15131 f hs hg)
  have h31 : f 216 = true := by simpa [CNF.Clause.eval] using (row21643 f hs hg)
  have h32 : f 130 = false := by simpa [CNF.Clause.eval, h3, h31] using (row10001 f hs hg)
  have h33 : f 141 = false := by simpa [CNF.Clause.eval, h28, h14] using (row9818 f hs hg)
  have h34 : f 152 = false := by simpa [CNF.Clause.eval, h10, h4] using (row8415 f hs hg)
  have h35 : f 163 = false := by simpa [CNF.Clause.eval, h3, h28] using (row2576 f hs hg)
  have h36 : f 174 = false := by simpa [CNF.Clause.eval, h31, h29] using (row9851 f hs hg)
  have h37 : f 185 = false := by simpa [CNF.Clause.eval, h6, h8] using (row7158 f hs hg)
  have h38 : f 196 = false := by simpa [CNF.Clause.eval, h12, h29] using (row7607 f hs hg)
  have h39 : f 218 = false := by simpa [CNF.Clause.eval, h6, h31] using (row491 f hs hg)
  have h40 : f 229 = false := by simpa [CNF.Clause.eval] using (row21621 f hs hg)
  have h41 : f 240 = false := by simpa [CNF.Clause.eval, h6, h12] using (row3395 f hs hg)
  have h42 : f 251 = false := by simpa [CNF.Clause.eval, h12, h1] using (row6070 f hs hg)
  have h43 : f 262 = false := by simpa [CNF.Clause.eval] using (row21604 f hs hg)
  have h44 : f 273 = false := by simpa [CNF.Clause.eval] using (row21615 f hs hg)
  have h45 : f 97 = true := by simpa [CNF.Clause.eval, h30, h2, h32, h33, h34, h35, h36, h37, h38, h18, h39, h40, h41, h42, h43, h44] using (row21180 f hs hg)
  have h46 : f 135 = false := by simpa [CNF.Clause.eval, h45, h3] using (row8978 f hs hg)
  have h47 : f 138 = false := by simpa [CNF.Clause.eval, h0, h22] using (row12841 f hs hg)
  have h48 : f 144 = false := by simpa [CNF.Clause.eval, h28, h4] using (row9227 f hs hg)
  have h49 : f 147 = false := by simpa [CNF.Clause.eval, h10, h12] using (row9430 f hs hg)
  have h50 : f 150 = false := by simpa [CNF.Clause.eval, h6] using (row21524 f hs hg)
  have h51 : f 153 = false := by simpa [CNF.Clause.eval, h6, h1] using (row13174 f hs hg)
  have h52 : f 162 = false := by simpa [CNF.Clause.eval, h45, h12] using (row13730 f hs hg)
  have h53 : f 165 = false := by simpa [CNF.Clause.eval] using (row21645 f hs hg)
  have h54 : f 168 = false := by simpa [CNF.Clause.eval] using (row21644 f hs hg)
  have h55 : f 171 = false := by simpa [CNF.Clause.eval] using (row21640 f hs hg)
  have h56 : f 177 = false := by simpa [CNF.Clause.eval, h10, h0] using (row2590 f hs hg)
  have h57 : f 180 = false := by simpa [CNF.Clause.eval, h0, h6] using (row4357 f hs hg)
  have h58 : f 156 = true := by simpa [CNF.Clause.eval, h7, h46, h47, h33, h48, h49, h50, h51, h11, h52, h53, h54, h55, h36, h56, h57] using (row19823 f hs hg)
  have h59 : f 129 = false := by simpa [CNF.Clause.eval, h58, h28] using (row6656 f hs hg)
  have h60 : f 139 = false := by simpa [CNF.Clause.eval, h28, h12] using (row10202 f hs hg)
  have h61 : f 149 = false := by simpa [CNF.Clause.eval, h10, h14] using (row9030 f hs hg)
  have h62 : f 154 = false := by simpa [CNF.Clause.eval, h31] using (row21522 f hs hg)
  have h63 : f 110 = false := by simpa [CNF.Clause.eval, h28, h22] using (row14871 f hs hg)
  have h64 : f 140 = false := by simpa [CNF.Clause.eval, h45, h28] using (row9968 f hs hg)
  have h65 : f 160 = false := by simpa [CNF.Clause.eval, h10, h6] using (row6687 f hs hg)
  have h66 : f 170 = false := by simpa [CNF.Clause.eval, h6, h29] using (row10233 f hs hg)
  have h67 : f 190 = false := by simpa [CNF.Clause.eval, h28, h0] using (row1810 f hs hg)
  have h68 : f 200 = false := by simpa [CNF.Clause.eval, h3, h12] using (row6700 f hs hg)
  have h69 : f 210 = false := by simpa [CNF.Clause.eval, h31, h4] using (row1571 f hs hg)
  have h70 : f 220 = false := by simpa [CNF.Clause.eval, h0, h8] using (row5808 f hs hg)
  have h71 : f 230 = false := by simpa [CNF.Clause.eval, h8, h22] using (row3411 f hs hg)
  have h72 : f 250 = false := by simpa [CNF.Clause.eval] using (row21626 f hs hg)
  have h73 : f 260 = false := by simpa [CNF.Clause.eval, h22, h29] using (row533 f hs hg)
  have h74 : f 270 = false := by simpa [CNF.Clause.eval] using (row21612 f hs hg)
  have h75 : f 120 = true := by simpa [CNF.Clause.eval, h63, h32, h64, h50, h65, h66, h57, h67, h68, h69, h70, h71, h41, h72, h73, h74] using (row21075 f hs hg)
  have h76 : f 24 = false := by simpa [CNF.Clause.eval, h75, h31] using (row17315 f hs hg)
  have h77 : f 121 = false := by simpa [CNF.Clause.eval, h3, h14] using (row11648 f hs hg)
  have h78 : f 131 = false := by simpa [CNF.Clause.eval, h10, h8] using (row12342 f hs hg)
  have h79 : f 161 = false := by simpa [CNF.Clause.eval, h45, h14] using (row13580 f hs hg)
  have h80 : f 181 = false := by simpa [CNF.Clause.eval] using (row21636 f hs hg)
  have h81 : f 201 = false := by simpa [CNF.Clause.eval, h6, h12] using (row3382 f hs hg)
  have h82 : f 211 = false := by simpa [CNF.Clause.eval, h8, h1] using (row7838 f hs hg)
  have h83 : f 221 = false := by simpa [CNF.Clause.eval] using (row21632 f hs hg)
  have h84 : f 241 = false := by simpa [CNF.Clause.eval, h29, h1] using (row4418 f hs hg)
  have h85 : f 261 = false := by simpa [CNF.Clause.eval] using (row21603 f hs hg)
  have h86 : f 111 = true := by simpa [CNF.Clause.eval, h77, h78, h33, h9, h79, h55, h80, h16, h81, h82, h83, h21, h84, h42, h85, h27] using (row21076 f hs hg)
  have h87 : f 39 = false := by simpa [CNF.Clause.eval, h86, h28] using (row14666 f hs hg)
  have h88 : f 54 = false := by simpa [CNF.Clause.eval, h58, h29] using (row17831 f hs hg)
  have h89 : f 69 = false := by simpa [CNF.Clause.eval, h58, h8] using (row16496 f hs hg)
  have h90 : f 84 = false := by simpa [CNF.Clause.eval, h75, h58] using (row8555 f hs hg)
  have h91 : f 99 = false := by simpa [CNF.Clause.eval, h10, h1] using (row16630 f hs hg)
  have h92 : f 189 = false := by simpa [CNF.Clause.eval, h31, h8] using (row6716 f hs hg)
  have h93 : f 204 = false := by simpa [CNF.Clause.eval, h28, h14] using (row5324 f hs hg)
  have h94 : f 219 = false := by simpa [CNF.Clause.eval, h4, h14] using (row770 f hs hg)
  have h95 : f 234 = false := by simpa [CNF.Clause.eval, h22] using (row21482 f hs hg)
  have h96 : f 249 = false := by simpa [CNF.Clause.eval, h28, h31] using (row8024 f hs hg)
  have h97 : f 264 = false := by simpa [CNF.Clause.eval] using (row21606 f hs hg)
  have h98 : f 114 = true := by simpa [CNF.Clause.eval, h76, h87, h88, h89, h90, h91, h59, h48, h11, h36, h92, h93, h94, h95, h96, h97] using (row21419 f hs hg)
  have h99 : f 164 = false := by simpa [CNF.Clause.eval, h98, h6] using (row11287 f hs hg)
  have h100 : f 169 = false := by simpa [CNF.Clause.eval, h0, h14] using (row6920 f hs hg)
  have h101 : f 179 = false := by simpa [CNF.Clause.eval, h12, h1] using (row10990 f hs hg)
  have h102 : f 203 = false := by simpa [CNF.Clause.eval, h6, h14] using (row2874 f hs hg)
  have h103 : f 217 = false := by simpa [CNF.Clause.eval] using (row21630 f hs hg)
  have h104 : f 224 = false := by simpa [CNF.Clause.eval, h3, h1] using (row11524 f hs hg)
  have h105 : f 238 = false := by simpa [CNF.Clause.eval, h29] using (row21480 f hs hg)
  have h106 : f 245 = false := by simpa [CNF.Clause.eval] using (row21619 f hs hg)
  have h107 : f 252 = false := by simpa [CNF.Clause.eval, h98, h28] using (row14327 f hs hg)
  have h108 : f 182 = true := by simpa [CNF.Clause.eval, h64, h49, h62, h79, h54, h15, h92, h38, h102, h69, h103, h104, h21, h105, h106, h107] using (row20655 f hs hg)
  have h109 : f 184 = false := by simpa [CNF.Clause.eval, h108, h28] using (row183 f hs hg)
  have h110 : f 194 = false := by simpa [CNF.Clause.eval, h14, h22] using (row7605 f hs hg)
  have h111 : f 134 = true := by simpa [CNF.Clause.eval, h2, h5, h59, h60, h48, h61, h62, h11, h99, h100, h36, h101, h109, h92, h110, h17] using (row20254 f hs hg)
  have h112 : f 115 = false := by simpa [CNF.Clause.eval, h58, h0] using (row9596 f hs hg)
  have h113 : f 136 = false := by simpa [CNF.Clause.eval, h0, h29] using (row13157 f hs hg)
  have h114 : f 157 = false := by simpa [CNF.Clause.eval, h31, h1] using (row12860 f hs hg)
  have h115 : f 178 = false := by simpa [CNF.Clause.eval, h0, h31] using (row4841 f hs hg)
  have h116 : f 192 = false := by simpa [CNF.Clause.eval, h14, h29] using (row8033 f hs hg)
  have h117 : f 206 = false := by simpa [CNF.Clause.eval, h10, h14] using (row4850 f hs hg)
  have h118 : f 213 = false := by simpa [CNF.Clause.eval] using (row21633 f hs hg)
  have h119 : f 122 = true := by simpa [CNF.Clause.eval, h30, h112, h59, h113, b0, h50, h114, h99, h55, h115, h37, h116, h17, h117, h118, h70] using (row20623 f hs hg)
  have h120 : f 133 = false := by simpa [CNF.Clause.eval, h86, h119] using (row2782 f hs hg)
  have h121 : f 142 = false := by simpa [CNF.Clause.eval, h45, h10] using (row10350 f hs hg)
  have h122 : f 148 = false := by simpa [CNF.Clause.eval, h108, h31] using (row8201 f hs hg)
  have h123 : f 166 = false := by simpa [CNF.Clause.eval] using (row21646 f hs hg)
  have h124 : f 172 = false := by simpa [CNF.Clause.eval, h6, h22] using (row9849 f hs hg)
  have h125 : f 145 = true := by simpa [CNF.Clause.eval, h32, h120, h113, h60, h121, h122, h9, h62, h114, h65, h35, h123, h100, h124, h15, h115] using (row19821 f hs hg)
  simpa [CNF.Clause.eval, h111, h125, h58] using (row2805 f hs hg)

private theorem node4 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube124)  : False := by
  cases h : f 143 with
  | false => exact node3 f hs hg  h
  | true => exact node2 f hs hg  h

theorem excludes124 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hc : MatchesCube f cube124) : False :=
  node4 f hs hc

#print axioms excludes124

end Green17Bridge.Sparse
